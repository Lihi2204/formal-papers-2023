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
import Mathlib.Data.List.Count
import Mathlib.Tactic.FinCases

/-!
# State-Deterministic Finite Automata with Translucent Letters: Example 4 and Propositions 2–5

This module formalizes the remaining Section 3 results of Benedek Nagy, *"State-deterministic
Finite Automata with Translucent Letters and Finite Automata with Nondeterministically
Translucent Letters"* (`arXiv:2309.02759`, `main.tex:314-378`): small SFAwtl examples, the
counterexample and sharp repair for Example 4, and Propositions 2–5.

## Main definitions

* `Papers.arxiv_2309_02759.aStarLang`, `bStarLang`, `aPlusLang`, `bPlusLang`, `aOrAAALang`,
  `abOrBALang`, `singleBLang`: concrete SFAwtl languages (`main.tex:314-316`, `main.tex:364`).
* `Papers.arxiv_2309_02759.starUnionStarAutomaton`: explicit 2-state SFAwtl accepting
  `a^* + b^*` (counterexample to Example 4, `main.tex:321-323`).

## Main results

* `Papers.arxiv_2309_02759.star_union_star_isSFAwtlLanguage` and
  `plus_union_plus_not_isSFAwtlLanguage`: counterexample and sharp repair (`a^+ + b^+`) for
  Example 4 (`main.tex:321-323`).
* `Papers.arxiv_2309_02759.sfawtl_not_closed_under_union`: Proposition 2 (`main.tex:327-329`).
* `Papers.arxiv_2309_02759.proposition_sfawtl_hierarchy`: Proposition 3 (`main.tex:333-336`).
* `Papers.arxiv_2309_02759.sfawtl_not_closed_under_compl`: Proposition 4 (`main.tex:343-357`).
* `Papers.arxiv_2309_02759.sfawtl_not_closed_under_concat`: Proposition 5 (`main.tex:360-377`).
-/

public section

namespace Papers.arxiv_2309_02759

/-! ### Small SFAwtl languages, Example 4 counterexample & sharp repair, Propositions 2–3 -/

section SmallSFAwtlAndUnion

/-- The language `a^*` over `{a, b}` (`main.tex:314`, `main.tex:322`). -/
def aStarLang : Language Letter2 :=
  { w | ∀ x ∈ w, x = .a }

/-- Membership characterization of `aStarLang`. -/
theorem mem_aStarLang_iff {w : List Letter2} : w ∈ aStarLang ↔ ∀ x ∈ w, x = .a :=
  Iff.rfl

/-- The language `b^*` over `{a, b}` (`main.tex:314`, `main.tex:322`). -/
def bStarLang : Language Letter2 :=
  { w | ∀ x ∈ w, x = .b }

/-- Membership characterization of `bStarLang`. -/
theorem mem_bStarLang_iff {w : List Letter2} : w ∈ bStarLang ↔ ∀ x ∈ w, x = .b :=
  Iff.rfl

/-- The language `a^+` over `{a, b}` (sharp repair of Example 4). -/
def aPlusLang : Language Letter2 :=
  { w | w ≠ [] ∧ ∀ x ∈ w, x = .a }

/-- Membership characterization of `aPlusLang`. -/
theorem mem_aPlusLang_iff {w : List Letter2} : w ∈ aPlusLang ↔ w ≠ [] ∧ ∀ x ∈ w, x = .a :=
  Iff.rfl

/-- The language `b^+` over `{a, b}` (sharp repair of Example 4). -/
def bPlusLang : Language Letter2 :=
  { w | w ≠ [] ∧ ∀ x ∈ w, x = .b }

/-- Membership characterization of `bPlusLang`. -/
theorem mem_bPlusLang_iff {w : List Letter2} : w ∈ bPlusLang ↔ w ≠ [] ∧ ∀ x ∈ w, x = .b :=
  Iff.rfl

/-- The finite language `{a, aaa}` over `{a, b}` (`main.tex:314`, `main.tex:364`). -/
def aOrAAALang : Language Letter2 :=
  { w | w = [.a] ∨ w = [.a, .a, .a] }

/-- Membership characterization of `aOrAAALang`. -/
theorem mem_aOrAAALang_iff {w : List Letter2} :
    w ∈ aOrAAALang ↔ w = [.a] ∨ w = [.a, .a, .a] :=
  Iff.rfl

/-- The finite language `{ab, ba}` over `{a, b}` (`main.tex:314-316`). -/
def abOrBALang : Language Letter2 :=
  { w | w = [.a, .b] ∨ w = [.b, .a] }

/-- Membership characterization of `abOrBALang`. -/
theorem mem_abOrBALang_iff {w : List Letter2} :
    w ∈ abOrBALang ↔ w = [.a, .b] ∨ w = [.b, .a] :=
  Iff.rfl

/-- The singleton language `{b}` over `{a, b}` (`main.tex:364`). -/
def singleBLang : Language Letter2 :=
  { w | w = [.b] }

/-- Membership characterization of `singleBLang`. -/
theorem mem_singleBLang_iff {w : List Letter2} : w ∈ singleBLang ↔ w = [.b] :=
  Iff.rfl

/-- `a^*` is accepted by a 1-state SFAwtl (`main.tex:314`). -/
theorem aStarLang_isSFAwtlLanguage : IsSFAwtlLanguage aStarLang := by
  let A : FAwntl Unit Letter2 :=
    { tau := fun _ ↦ {.a}
      initial := {()}
      accept := {()}
      delta := fun _ _ ↦ ∅ }
  have hA : A.IsSFAwtl := by
    rw [FAwntl.isSFAwtl_iff, FAwntl.isDisjoint_iff, FAwntl.isStateDeterministic_iff]
    refine ⟨fun _ _ _ ↦ rfl, ⟨(), Set.mem_singleton _, fun _ h ↦ h⟩, ?_⟩
    intro _ _ _ _ _ hp₁
    exact False.elim hp₁
  refine isSFAwtlLanguage_iff.mpr ⟨Unit, inferInstance, A, hA, ?_⟩
  ext w
  rw [FAwntl.mem_language_of_unique_initial (q₀ := ()) (Set.mem_singleton _) (fun _ h ↦ h),
    mem_aStarLang_iff]
  constructor
  · intro hacc
    rcases FAwntl.acceptsFrom_iff.mp hacc with ⟨c, hsteps, hc⟩
    rcases Relation.ReflTransGen.cases_head hsteps with rfl | ⟨_, hstep, -⟩
    · exact fun x hx ↦ (FAwntl.isAcceptingConfig_iff.mp hc).2 x hx
    · rcases FAwntl.step_iff.mp hstep with ⟨_, _, _, -, hδ, -, -⟩
      exact False.elim hδ
  · intro hw
    exact FAwntl.acceptsFrom_of_isAcceptingConfig (Set.mem_singleton _) (fun x hx ↦ hw x hx)

/-- `b^*` is accepted by a 1-state SFAwtl (`main.tex:314`). -/
theorem bStarLang_isSFAwtlLanguage : IsSFAwtlLanguage bStarLang := by
  let A : FAwntl Unit Letter2 :=
    { tau := fun _ ↦ {.b}
      initial := {()}
      accept := {()}
      delta := fun _ _ ↦ ∅ }
  have hA : A.IsSFAwtl := by
    rw [FAwntl.isSFAwtl_iff, FAwntl.isDisjoint_iff, FAwntl.isStateDeterministic_iff]
    refine ⟨fun _ _ _ ↦ rfl, ⟨(), Set.mem_singleton _, fun _ h ↦ h⟩, ?_⟩
    intro _ _ _ _ _ hp₁
    exact False.elim hp₁
  refine isSFAwtlLanguage_iff.mpr ⟨Unit, inferInstance, A, hA, ?_⟩
  ext w
  rw [FAwntl.mem_language_of_unique_initial (q₀ := ()) (Set.mem_singleton _) (fun _ h ↦ h),
    mem_bStarLang_iff]
  constructor
  · intro hacc
    rcases FAwntl.acceptsFrom_iff.mp hacc with ⟨c, hsteps, hc⟩
    rcases Relation.ReflTransGen.cases_head hsteps with rfl | ⟨_, hstep, -⟩
    · exact fun x hx ↦ (FAwntl.isAcceptingConfig_iff.mp hc).2 x hx
    · rcases FAwntl.step_iff.mp hstep with ⟨_, _, _, -, hδ, -, -⟩
      exact False.elim hδ
  · intro hw
    exact FAwntl.acceptsFrom_of_isAcceptingConfig (Set.mem_singleton _) (fun x hx ↦ hw x hx)

/-- When a state `q` has no translucent letters and no transition on `x`, no word starting with `x`
is accepted from `q`. -/
private lemma not_acceptsFrom_cons_of_empty {Q α : Type*} {A : FAwntl Q α} {q : Q} {x : α}
    {v : List α} (htau : A.tau q = ∅) (hδ : A.delta q x = ∅) :
    ¬ A.AcceptsFrom q (x :: v) := by
  intro hacc
  have hvis : ∃ y ∈ x :: v, y ∉ A.tau q := ⟨x, List.mem_cons_self, by rw [htau]; exact id⟩
  obtain ⟨_, _, hs, -⟩ := (FAwntl.acceptsFrom_iff_exists_step hvis).mp hacc
  rcases FAwntl.step_iff.mp hs with ⟨u, _, b', hu, hδ', hw, -⟩
  cases u with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at hw
    rcases hw with ⟨rfl, -⟩
    rw [hδ] at hδ'
    exact hδ'
  | cons y _ =>
    have hy := hu y List.mem_cons_self
    rw [htau] at hy
    exact hy

/-- For any letter `c`, the language `c^+` is accepted by a 2-state SFAwtl. -/
private lemma letterPlus_isSFAwtlLanguage (c : Letter2) :
    IsSFAwtlLanguage { w : List Letter2 | w ≠ [] ∧ ∀ x ∈ w, x = c } := by
  let A : FAwntl Bool Letter2 :=
    { tau := fun q ↦ if q then {c} else ∅
      initial := {false}
      accept := {true}
      delta := fun q x ↦ if !q ∧ x = c then {true} else ∅ }
  have hA : A.IsSFAwtl := by
    rw [FAwntl.isSFAwtl_iff, FAwntl.isDisjoint_iff, FAwntl.isStateDeterministic_iff]
    refine ⟨?_, ⟨false, Set.mem_singleton _, fun _ h ↦ h⟩, ?_⟩
    · intro q x hx
      cases q <;> simp [A] at hx ⊢
    · intro q x y p₁ p₂ hp₁ hp₂
      cases q
      · by_cases hx : x = c <;> by_cases hy : y = c <;> simp [A, hx, hy] at hp₁ hp₂
        exact hp₁.trans hp₂.symm
      · simp [A] at hp₁
  obtain ⟨hdisj, hsd⟩ := FAwntl.isSFAwtl_iff.mp hA
  refine isSFAwtlLanguage_iff.mpr ⟨Bool, inferInstance, A, hA, ?_⟩
  ext w
  rw [FAwntl.mem_language_of_unique_initial (q₀ := false) (Set.mem_singleton _) (fun _ h ↦ h)]
  change A.AcceptsFrom false w ↔ w ≠ [] ∧ ∀ x ∈ w, x = c
  cases w with
  | nil =>
    simp [FAwntl.acceptsFrom_nil_iff, A]
  | cons x v =>
    by_cases hxc : x = c
    · subst hxc
      have hs : A.Step (false, x :: v) (true, v) :=
        FAwntl.step_iff.mpr ⟨[], v, x, by simp, by simp [A], rfl, rfl⟩
      rw [FAwntl.acceptsFrom_step_iff hdisj hsd.isDeterministic hs]
      constructor
      · intro hacc
        rcases FAwntl.acceptsFrom_iff.mp hacc with ⟨cfg, hsteps, hc⟩
        rcases Relation.ReflTransGen.cases_head hsteps with rfl | ⟨_, hstep, -⟩
        · refine ⟨List.cons_ne_nil _ _, fun y hy ↦ ?_⟩
          rcases List.mem_cons.mp hy with rfl | hy'
          · rfl
          · exact (FAwntl.isAcceptingConfig_iff.mp hc).2 y hy'
        · rcases FAwntl.step_iff.mp hstep with ⟨_, _, _, -, hδ, -, -⟩
          simp [A] at hδ
      · rintro ⟨-, hw⟩
        exact FAwntl.acceptsFrom_of_isAcceptingConfig (Set.mem_singleton _) fun y hy ↦
          hw y (List.mem_cons_of_mem _ hy)
    · constructor
      · exact fun h ↦ absurd h (not_acceptsFrom_cons_of_empty rfl (by simp [A, hxc]))
      · rintro ⟨-, hw⟩
        exact absurd (hw x List.mem_cons_self) hxc

/-- `a^+` is accepted by a 2-state SFAwtl. -/
theorem aPlusLang_isSFAwtlLanguage : IsSFAwtlLanguage aPlusLang :=
  letterPlus_isSFAwtlLanguage .a

/-- `b^+` is accepted by a 2-state SFAwtl. -/
theorem bPlusLang_isSFAwtlLanguage : IsSFAwtlLanguage bPlusLang :=
  letterPlus_isSFAwtlLanguage .b

/-- `{a, aaa}` is accepted by a 4-state SFAwtl (`main.tex:314`, `main.tex:364`). -/
theorem aOrAAALang_isSFAwtlLanguage : IsSFAwtlLanguage aOrAAALang := by
  let A : FAwntl (Fin 4) Letter2 :=
    { tau := fun _ ↦ ∅
      initial := {0}
      accept := {1, 3}
      delta := fun q x ↦ match q, x with
        | 0, .a => {1}
        | 1, .a => {2}
        | 2, .a => {3}
        | _, _ => ∅ }
  have hA : A.IsSFAwtl := by
    rw [FAwntl.isSFAwtl_iff, FAwntl.isDisjoint_iff, FAwntl.isStateDeterministic_iff]
    refine ⟨fun _ _ h ↦ False.elim h, ⟨0, Set.mem_singleton _, fun _ h ↦ h⟩, ?_⟩
    intro q x y p₁ p₂ hp₁ hp₂
    fin_cases q <;> cases x <;> cases y <;> simp [A] at hp₁ hp₂
    all_goals exact hp₁.trans hp₂.symm
  obtain ⟨hdisj, hsd⟩ := FAwntl.isSFAwtl_iff.mp hA
  have hq3 : ∀ w, A.AcceptsFrom 3 w ↔ w = [] := by
    intro w
    cases w with
    | nil => simp [FAwntl.acceptsFrom_nil_iff, A]
    | cons x v =>
      constructor
      · exact fun h ↦ absurd h (not_acceptsFrom_cons_of_empty rfl (by cases x <;> rfl))
      · intro h; cases h
  have hq2 : ∀ w, A.AcceptsFrom 2 w ↔ w = [.a] := by
    intro w
    cases w with
    | nil => simp [FAwntl.acceptsFrom_nil_iff, A]
    | cons x v =>
      cases x with
      | a =>
        have hs : A.Step (2, .a :: v) (3, v) :=
          FAwntl.step_iff.mpr ⟨[], v, .a, by simp, Set.mem_singleton _, rfl, rfl⟩
        rw [FAwntl.acceptsFrom_step_iff hdisj hsd.isDeterministic hs, hq3]
        simp
      | b =>
        constructor
        · exact fun h ↦ absurd h (not_acceptsFrom_cons_of_empty rfl rfl)
        · intro h; cases h
  have hq1 : ∀ w, A.AcceptsFrom 1 w ↔ w = [] ∨ w = [.a, .a] := by
    intro w
    cases w with
    | nil => simp [FAwntl.acceptsFrom_nil_iff, A]
    | cons x v =>
      cases x with
      | a =>
        have hs : A.Step (1, .a :: v) (2, v) :=
          FAwntl.step_iff.mpr ⟨[], v, .a, by simp, Set.mem_singleton _, rfl, rfl⟩
        rw [FAwntl.acceptsFrom_step_iff hdisj hsd.isDeterministic hs, hq2]
        simp
      | b =>
        constructor
        · exact fun h ↦ absurd h (not_acceptsFrom_cons_of_empty rfl rfl)
        · intro h; rcases h with h | h <;> cases h
  refine isSFAwtlLanguage_iff.mpr ⟨Fin 4, inferInstance, A, hA, ?_⟩
  ext w
  rw [FAwntl.mem_language_of_unique_initial (q₀ := (0 : Fin 4)) (Set.mem_singleton _)
    (fun _ h ↦ h), mem_aOrAAALang_iff]
  cases w with
  | nil => simp [FAwntl.acceptsFrom_nil_iff, A]
  | cons x v =>
    cases x with
    | a =>
      have hs : A.Step (0, .a :: v) (1, v) :=
        FAwntl.step_iff.mpr ⟨[], v, .a, by simp, Set.mem_singleton _, rfl, rfl⟩
      rw [FAwntl.acceptsFrom_step_iff hdisj hsd.isDeterministic hs, hq1]
      simp
    | b =>
      constructor
      · exact fun h ↦ absurd h (not_acceptsFrom_cons_of_empty rfl rfl)
      · intro h; rcases h with h | h <;> cases h

/-- `{ab, ba}` is accepted by a 3-state SFAwtl (`main.tex:314-316`). -/
theorem abOrBALang_isSFAwtlLanguage : IsSFAwtlLanguage abOrBALang := by
  let A : FAwntl (Fin 3) Letter2 :=
    { tau := fun q ↦ match q with
        | 0 => {.a}
        | _ => ∅
      initial := {0}
      accept := {2}
      delta := fun q x ↦ match q, x with
        | 0, .b => {1}
        | 1, .a => {2}
        | _, _ => ∅ }
  have hA : A.IsSFAwtl := by
    rw [FAwntl.isSFAwtl_iff, FAwntl.isDisjoint_iff, FAwntl.isStateDeterministic_iff]
    refine ⟨?_, ⟨0, Set.mem_singleton _, fun _ h ↦ h⟩, ?_⟩
    · intro q x hx
      fin_cases q <;> cases x <;> simp [A] at hx ⊢
    · intro q x y p₁ p₂ hp₁ hp₂
      fin_cases q <;> cases x <;> cases y <;> simp [A] at hp₁ hp₂
      all_goals exact hp₁.trans hp₂.symm
  obtain ⟨hdisj, hsd⟩ := FAwntl.isSFAwtl_iff.mp hA
  have hq2 : ∀ w, A.AcceptsFrom 2 w ↔ w = [] := by
    intro w
    cases w with
    | nil => simp [FAwntl.acceptsFrom_nil_iff, A]
    | cons x v =>
      constructor
      · exact fun h ↦ absurd h (not_acceptsFrom_cons_of_empty rfl (by cases x <;> rfl))
      · intro h; cases h
  have hq1 : ∀ w, A.AcceptsFrom 1 w ↔ w = [.a] := by
    intro w
    cases w with
    | nil => simp [FAwntl.acceptsFrom_nil_iff, A]
    | cons x v =>
      cases x with
      | a =>
        have hs : A.Step (1, .a :: v) (2, v) :=
          FAwntl.step_iff.mpr ⟨[], v, .a, by simp, Set.mem_singleton _, rfl, rfl⟩
        rw [FAwntl.acceptsFrom_step_iff hdisj hsd.isDeterministic hs, hq2]
        simp
      | b =>
        constructor
        · exact fun h ↦ absurd h (not_acceptsFrom_cons_of_empty rfl rfl)
        · intro h; cases h
  refine isSFAwtlLanguage_iff.mpr ⟨Fin 3, inferInstance, A, hA, ?_⟩
  ext w
  rw [FAwntl.mem_language_of_unique_initial (q₀ := (0 : Fin 3)) (Set.mem_singleton _)
    (fun _ h ↦ h), mem_abOrBALang_iff]
  constructor
  · intro hacc
    rcases FAwntl.acceptsFrom_iff.mp hacc with ⟨c, hsteps, hc⟩
    rcases Relation.ReflTransGen.cases_head hsteps with rfl | ⟨⟨q₁, w₁⟩, hs, hrest⟩
    · exact absurd (FAwntl.isAcceptingConfig_iff.mp hc).1 (by simp [A])
    · rcases FAwntl.step_iff.mp hs with ⟨u, v, x, hu, hδ, hw, hw₁⟩
      have hx : x = .b ∧ q₁ = 1 := by
        cases x with
        | a => simp [A] at hδ
        | b => exact ⟨rfl, hδ⟩
      rcases hx with ⟨rfl, rfl⟩
      dsimp only at hw hw₁
      subst hw hw₁
      have h1 : u ++ v = [.a] :=
        (hq1 (u ++ v)).mp (FAwntl.acceptsFrom_iff.mpr ⟨c, hrest, hc⟩)
      cases u with
      | nil =>
        simp only [List.nil_append] at h1
        subst h1
        exact Or.inr rfl
      | cons y u' =>
        have hy : y = .a := hu y List.mem_cons_self
        subst hy
        simp only [List.cons_append, List.cons.injEq, true_and] at h1
        rcases List.append_eq_nil_iff.mp h1 with ⟨rfl, rfl⟩
        exact Or.inl rfl
  · rintro (rfl | rfl)
    · have hs : A.Step (0, [.a, .b]) (1, [.a]) :=
        FAwntl.step_iff.mpr ⟨[.a], [], .b, by simp [A], Set.mem_singleton _, rfl, rfl⟩
      exact ((hq1 [.a]).mpr rfl).of_step hs
    · have hs : A.Step (0, [.b, .a]) (1, [.a]) :=
        FAwntl.step_iff.mpr ⟨[], [.a], .b, by simp, Set.mem_singleton _, rfl, rfl⟩
      exact ((hq1 [.a]).mpr rfl).of_step hs

/-- `{b}` is accepted by a 2-state SFAwtl (`main.tex:364`). -/
theorem singleBLang_isSFAwtlLanguage : IsSFAwtlLanguage singleBLang := by
  let A : FAwntl Bool Letter2 :=
    { tau := fun _ ↦ ∅
      initial := {false}
      accept := {true}
      delta := fun q x ↦ match q, x with
        | false, .b => {true}
        | _, _ => ∅ }
  have hA : A.IsSFAwtl := by
    rw [FAwntl.isSFAwtl_iff, FAwntl.isDisjoint_iff, FAwntl.isStateDeterministic_iff]
    refine ⟨fun _ _ h ↦ False.elim h, ⟨false, Set.mem_singleton _, fun _ h ↦ h⟩, ?_⟩
    intro q x y p₁ p₂ hp₁ hp₂
    cases q <;> cases x <;> cases y <;> simp [A] at hp₁ hp₂
    exact hp₁.trans hp₂.symm
  obtain ⟨hdisj, hsd⟩ := FAwntl.isSFAwtl_iff.mp hA
  have hq1 : ∀ w, A.AcceptsFrom true w ↔ w = [] := by
    intro w
    cases w with
    | nil => simp [FAwntl.acceptsFrom_nil_iff, A]
    | cons x v =>
      constructor
      · exact fun h ↦ absurd h (not_acceptsFrom_cons_of_empty rfl (by cases x <;> rfl))
      · intro h; cases h
  refine isSFAwtlLanguage_iff.mpr ⟨Bool, inferInstance, A, hA, ?_⟩
  ext w
  rw [FAwntl.mem_language_of_unique_initial (q₀ := false) (Set.mem_singleton _) (fun _ h ↦ h),
    mem_singleBLang_iff]
  cases w with
  | nil => simp [FAwntl.acceptsFrom_nil_iff, A]
  | cons x v =>
    cases x with
    | b =>
      have hs : A.Step (false, .b :: v) (true, v) :=
        FAwntl.step_iff.mpr ⟨[], v, .b, by simp, Set.mem_singleton _, rfl, rfl⟩
      rw [FAwntl.acceptsFrom_step_iff hdisj hsd.isDeterministic hs, hq1]
      simp
    | a =>
      constructor
      · exact fun h ↦ absurd h (not_acceptsFrom_cons_of_empty rfl rfl)
      · intro h; cases h

/-- Explicit 2-state SFAwtl accepting `a^* + b^*` over `{a, b}` (counterexample to Example 4,
`main.tex:321-323`). Here `false` has `τ = {a}` and `δ(false, b) = {true}`, while `true` has
`τ = ∅` and `δ(true, b) = {true}`, and both states are final. -/
def starUnionStarAutomaton : FAwntl Bool Letter2 where
  tau q := match q with
    | false => {.a}
    | true => ∅
  initial := {false}
  accept := {false, true}
  delta q x := match q, x with
    | false, .b => {true}
    | true, .b => {true}
    | _, _ => ∅

/-- `starUnionStarAutomaton` is an SFAwtl (disjoint and state-deterministic). -/
theorem starUnionStarAutomaton_isSFAwtl : starUnionStarAutomaton.IsSFAwtl := by
  rw [FAwntl.isSFAwtl_iff, FAwntl.isDisjoint_iff, FAwntl.isStateDeterministic_iff]
  refine ⟨?_, ⟨false, Set.mem_singleton _, fun _ h ↦ h⟩, ?_⟩
  · intro q x hx
    cases q <;> cases x <;> simp [starUnionStarAutomaton] at hx ⊢
  · intro q x y p₁ p₂ hp₁ hp₂
    cases q <;> cases x <;> cases y <;> simp [starUnionStarAutomaton] at hp₁ hp₂
    all_goals exact hp₁.trans hp₂.symm

/-- `starUnionStarAutomaton` accepts precisely `a^* + b^*`. -/
theorem starUnionStarAutomaton_language :
    starUnionStarAutomaton.language = aStarLang + bStarLang := by
  obtain ⟨hdisj, hsd⟩ := FAwntl.isSFAwtl_iff.mp starUnionStarAutomaton_isSFAwtl
  have htrue : ∀ w : List Letter2, starUnionStarAutomaton.AcceptsFrom true w ↔ w ∈ bStarLang := by
    intro w
    induction w with
    | nil =>
      simp [FAwntl.acceptsFrom_nil_iff, starUnionStarAutomaton, mem_bStarLang_iff]
    | cons x v ih =>
      cases x with
      | b =>
        have hs : starUnionStarAutomaton.Step (true, .b :: v) (true, v) :=
          FAwntl.step_iff.mpr ⟨[], v, .b, by simp, Set.mem_singleton _, rfl, rfl⟩
        rw [FAwntl.acceptsFrom_step_iff hdisj hsd.isDeterministic hs, ih, mem_bStarLang_iff,
          mem_bStarLang_iff]
        constructor
        · intro hv y hy
          rcases List.mem_cons.mp hy with rfl | hy'
          · rfl
          · exact hv y hy'
        · intro hw y hy
          exact hw y (List.mem_cons_of_mem _ hy)
      | a =>
        rw [mem_bStarLang_iff]
        constructor
        · intro hacc
          have hvis : ∃ y ∈ Letter2.a :: v, y ∉ starUnionStarAutomaton.tau true :=
            ⟨.a, List.mem_cons_self, by simp [starUnionStarAutomaton]⟩
          obtain ⟨_, _, hs, -⟩ := (FAwntl.acceptsFrom_iff_exists_step hvis).mp hacc
          rcases FAwntl.step_iff.mp hs with ⟨u, _, b', hu, hδ, hw, -⟩
          cases u with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at hw
            rcases hw with ⟨rfl, -⟩
            simp [starUnionStarAutomaton] at hδ
          | cons y _ => exact False.elim (hu y List.mem_cons_self)
        · intro hw
          cases hw .a List.mem_cons_self
  ext w
  rw [FAwntl.mem_language_of_unique_initial (q₀ := false) (Set.mem_singleton _) (fun _ h ↦ h),
    Language.mem_add, mem_aStarLang_iff, mem_bStarLang_iff]
  by_cases hb : Letter2.b ∈ w
  · obtain ⟨u, v, rfl, hu⟩ := split_first_mem Letter2.b hb
    have hu_a : ∀ y ∈ u, y = .a := fun y hy ↦ by
      cases y with
      | a => rfl
      | b => exact absurd rfl (hu .b hy)
    have hs : starUnionStarAutomaton.Step (false, u ++ .b :: v) (true, u ++ v) :=
      FAwntl.step_iff.mpr ⟨u, v, .b, fun y hy ↦ hu_a y hy, Set.mem_singleton _, rfl, rfl⟩
    rw [FAwntl.acceptsFrom_step_iff hdisj hsd.isDeterministic hs, htrue, mem_bStarLang_iff]
    constructor
    · intro huv
      refine Or.inr fun y hy ↦ ?_
      rcases List.mem_append.mp hy with hyu | hyv
      · exact huv y (List.mem_append_left v hyu)
      · rcases List.mem_cons.mp hyv with rfl | hyv'
        · rfl
        · exact huv y (List.mem_append_right u hyv')
    · rintro (ha | hb_all)
      · cases ha .b (List.mem_append_right u List.mem_cons_self)
      · intro y hy
        rcases List.mem_append.mp hy with hyu | hyv
        · exact hb_all y (List.mem_append_left _ hyu)
        · exact hb_all y (List.mem_append_right u (List.mem_cons_of_mem _ hyv))
  · have ha : ∀ y ∈ w, y = .a := fun y hy ↦ by
      cases y with
      | a => rfl
      | b => exact absurd hy hb
    have htau : ∀ y ∈ w, y ∈ starUnionStarAutomaton.tau false := fun y hy ↦ ha y hy
    rw [FAwntl.acceptsFrom_of_forall_mem_tau_iff hdisj htau]
    exact ⟨fun _ ↦ Or.inl ha, fun _ ↦ Or.inl rfl⟩

/-- Counterexample to Example 4 (`main.tex:321-323`): contrary to the paper's claim, `a^* + b^*`
is accepted by the 2-state SFAwtl `starUnionStarAutomaton`. -/
theorem star_union_star_isSFAwtlLanguage : IsSFAwtlLanguage (aStarLang + bStarLang) :=
  isSFAwtlLanguage_iff.mpr
    ⟨Bool, inferInstance, starUnionStarAutomaton, starUnionStarAutomaton_isSFAwtl,
      starUnionStarAutomaton_language⟩

/-- The sharp replacement `a^+ + b^+` for Example 4 is regular. -/
theorem plus_union_plus_isRegular : (aPlusLang + bPlusLang).IsRegular := by
  let M : DFA Letter2 (Fin 4) :=
    { start := 0
      accept := {1, 2}
      step := fun q x ↦ match q, x with
        | 0, .a => 1
        | 0, .b => 2
        | 1, .a => 1
        | 2, .b => 2
        | _, _ => 3 }
  have hdead : ∀ w : List Letter2, M.evalFrom 3 w = 3 := by
    intro w
    induction w with
    | nil => rfl
    | cons x v ih =>
      rw [DFA.evalFrom_cons]
      have hst : M.step 3 x = 3 := by cases x <;> rfl
      rw [hst, ih]
  have hq1 : ∀ w, M.evalFrom 1 w ∈ M.accept ↔ ∀ x ∈ w, x = .a := by
    intro w
    induction w with
    | nil => simp [M]
    | cons x v ih =>
      rw [DFA.evalFrom_cons]
      cases x with
      | a =>
        change M.evalFrom 1 v ∈ M.accept ↔ _
        rw [ih]
        simp
      | b =>
        change M.evalFrom 3 v ∈ M.accept ↔ _
        rw [hdead]
        simp [M]
  have hq2 : ∀ w, M.evalFrom 2 w ∈ M.accept ↔ ∀ x ∈ w, x = .b := by
    intro w
    induction w with
    | nil => simp [M]
    | cons x v ih =>
      rw [DFA.evalFrom_cons]
      cases x with
      | b =>
        change M.evalFrom 2 v ∈ M.accept ↔ _
        rw [ih]
        simp
      | a =>
        change M.evalFrom 3 v ∈ M.accept ↔ _
        rw [hdead]
        simp [M]
  refine ⟨Fin 4, inferInstance, M, ?_⟩
  ext w
  rw [DFA.mem_accepts, DFA.eval, Language.mem_add, mem_aPlusLang_iff, mem_bPlusLang_iff]
  cases w with
  | nil => simp [M]
  | cons x v =>
    rw [DFA.evalFrom_cons]
    cases x with
    | a =>
      change M.evalFrom 1 v ∈ M.accept ↔ _
      rw [hq1]
      constructor
      · intro hv
        exact Or.inl ⟨List.cons_ne_nil _ _, fun y hy ↦ by
          rcases List.mem_cons.mp hy with rfl | hy'
          · rfl
          · exact hv y hy'⟩
      · rintro (⟨-, hw⟩ | ⟨-, hw⟩)
        · exact fun y hy ↦ hw y (List.mem_cons_of_mem _ hy)
        · cases hw .a List.mem_cons_self
    | b =>
      change M.evalFrom 2 v ∈ M.accept ↔ _
      rw [hq2]
      constructor
      · intro hv
        exact Or.inr ⟨List.cons_ne_nil _ _, fun y hy ↦ by
          rcases List.mem_cons.mp hy with rfl | hy'
          · rfl
          · exact hv y hy'⟩
      · rintro (⟨-, hw⟩ | ⟨-, hw⟩)
        · cases hw .b List.mem_cons_self
        · exact fun y hy ↦ hw y (List.mem_cons_of_mem _ hy)

/-- Sharp repair of Example 4 (`main.tex:321-323`): the regular language `a^+ + b^+` is not
accepted by any SFAwtl. -/
theorem plus_union_plus_not_isSFAwtlLanguage : ¬ IsSFAwtlLanguage (aPlusLang + bPlusLang) := by
  intro hSFA
  rcases isSFAwtlLanguage_iff.mp hSFA with ⟨Q, _, A, hA, hlang⟩
  obtain ⟨hdisj, hsd⟩ := FAwntl.isSFAwtl_iff.mp hA
  obtain ⟨hinit, hsd_step⟩ := FAwntl.isStateDeterministic_iff.mp hsd
  obtain ⟨q₀, hq₀, huniq⟩ := hinit
  have hmem : ∀ w, w ∈ aPlusLang + bPlusLang ↔ A.AcceptsFrom q₀ w := by
    intro w
    rw [← hlang, FAwntl.mem_language_of_unique_initial hq₀ huniq]
  have hq₀_not_acc : q₀ ∉ A.accept := by
    intro hacc
    have hnil : ([] : List Letter2) ∈ aPlusLang + bPlusLang :=
      (hmem []).mpr (FAwntl.acceptsFrom_nil_iff.mpr hacc)
    rcases hnil with ⟨hne, -⟩ | ⟨hne, -⟩ <;> exact hne rfl
  have ha_not_tau : Letter2.a ∉ A.tau q₀ := by
    intro htau
    have hacc : A.AcceptsFrom q₀ [.a] :=
      (hmem [.a]).mp (Or.inl ⟨List.cons_ne_nil _ _, by simp⟩)
    exact hq₀_not_acc ((FAwntl.acceptsFrom_of_forall_mem_tau_iff hdisj (by simpa)).mp hacc)
  have hb_not_tau : Letter2.b ∉ A.tau q₀ := by
    intro htau
    have hacc : A.AcceptsFrom q₀ [.b] :=
      (hmem [.b]).mp (Or.inr ⟨List.cons_ne_nil _ _, by simp⟩)
    exact hq₀_not_acc ((FAwntl.acceptsFrom_of_forall_mem_tau_iff hdisj (by simpa)).mp hacc)
  have hacc_a : A.AcceptsFrom q₀ [.a] :=
    (hmem [.a]).mp (Or.inl ⟨List.cons_ne_nil _ _, by simp⟩)
  have hacc_b : A.AcceptsFrom q₀ [.b] :=
    (hmem [.b]).mp (Or.inr ⟨List.cons_ne_nil _ _, by simp⟩)
  obtain ⟨q₁, _, hs₁, -⟩ :=
    (FAwntl.acceptsFrom_iff_exists_step ⟨Letter2.a, List.mem_cons_self, ha_not_tau⟩).mp hacc_a
  obtain ⟨q₂, _, hs₂, -⟩ :=
    (FAwntl.acceptsFrom_iff_exists_step ⟨Letter2.b, List.mem_cons_self, hb_not_tau⟩).mp hacc_b
  rcases FAwntl.step_iff.mp hs₁ with ⟨u₁, v₁, x₁, hu₁, hδ₁, hw₁, -⟩
  rcases FAwntl.step_iff.mp hs₂ with ⟨u₂, v₂, x₂, hu₂, hδ₂, hw₂, -⟩
  have hu₁_nil : u₁ = [] := by
    cases u₁ with
    | nil => rfl
    | cons y _ => cases y with
      | a => exact absurd (hu₁ .a List.mem_cons_self) ha_not_tau
      | b => exact absurd (hu₁ .b List.mem_cons_self) hb_not_tau
  have hu₂_nil : u₂ = [] := by
    cases u₂ with
    | nil => rfl
    | cons y _ => cases y with
      | a => exact absurd (hu₂ .a List.mem_cons_self) ha_not_tau
      | b => exact absurd (hu₂ .b List.mem_cons_self) hb_not_tau
  subst hu₁_nil hu₂_nil
  simp only [List.nil_append, List.cons.injEq] at hw₁ hw₂
  rcases hw₁ with ⟨rfl, -⟩
  rcases hw₂ with ⟨rfl, -⟩
  have hq12 : q₁ = q₂ := hsd_step q₀ .a .b q₁ q₂ hδ₁ hδ₂
  subst hq12
  have hstep_ab : A.Step (q₀, [.a, .b]) (q₁, [.b]) :=
    FAwntl.step_iff.mpr ⟨[], [.b], .a, by simp, hδ₁, rfl, rfl⟩
  have hstep_bb : A.Step (q₀, [.b, .b]) (q₁, [.b]) :=
    FAwntl.step_iff.mpr ⟨[], [.b], .b, by simp, hδ₂, rfl, rfl⟩
  have hiff : A.AcceptsFrom q₀ [.a, .b] ↔ A.AcceptsFrom q₀ [.b, .b] :=
    (FAwntl.acceptsFrom_step_iff hdisj hsd.isDeterministic hstep_ab).trans
      (FAwntl.acceptsFrom_step_iff hdisj hsd.isDeterministic hstep_bb).symm
  have hbb : ([.b, .b] : List Letter2) ∈ aPlusLang + bPlusLang :=
    Or.inr ⟨List.cons_ne_nil _ _, by simp⟩
  have hab : ([.a, .b] : List Letter2) ∈ aPlusLang + bPlusLang :=
    (hmem [.a, .b]).mpr (hiff.mpr ((hmem [.b, .b]).mp hbb))
  rcases hab with ⟨-, ha_all⟩ | ⟨-, hb_all⟩
  · cases ha_all .b (by simp)
  · cases hb_all .a (by simp)

/-- Proposition 2 (`main.tex:327-329`): the language class accepted by SFAwtl is not closed
under union. -/
theorem sfawtl_not_closed_under_union :
    ∃ (L₁ L₂ : Language Letter2),
      IsSFAwtlLanguage L₁ ∧ IsSFAwtlLanguage L₂ ∧ ¬ IsSFAwtlLanguage (L₁ + L₂) :=
  ⟨aPlusLang, bPlusLang, aPlusLang_isSFAwtlLanguage, bPlusLang_isSFAwtlLanguage,
    plus_union_plus_not_isSFAwtlLanguage⟩

/-- Proposition 3 (`main.tex:333-336`): every SFAwtl is a DFAwtl, and the class of SFAwtl
languages contains non-context-free languages while omitting some regular languages. -/
theorem proposition_sfawtl_hierarchy.{u, v} :
    (∀ {Q : Type u} {α : Type v} (A : FAwntl Q α), A.IsSFAwtl → A.IsDFAwtl) ∧
    (∀ {α : Type v} (L : Language α), IsSFAwtlLanguage L → IsDFAwtlLanguage L) ∧
    (∃ L : Language Letter4, IsSFAwtlLanguage L ∧ ¬ L.IsContextFree) ∧
    (∃ R : Language Letter2, R.IsRegular ∧ ¬ IsSFAwtlLanguage R) :=
  ⟨fun _ h ↦ h.isDFAwtl,
   fun _ h ↦ isDFAwtlLanguage_of_isSFAwtlLanguage h,
   ⟨ex3Automaton.language, ex3Automaton_language_isSFAwtlLanguage,
     ex3Automaton_language_not_isContextFree⟩,
   ⟨aPlusLang + bPlusLang, plus_union_plus_isRegular, plus_union_plus_not_isSFAwtlLanguage⟩⟩

end SmallSFAwtlAndUnion

/-! ### Proposition 4: SFAwtl is not closed under complement (`main.tex:343-357`) -/

section Proposition4

private lemma mem_dyckLang_zero_one : ([.zero, .one] : List Bit) ∈ dyckLang := by
  refine mem_dyckLang_iff.mpr ⟨by decide, fun i ↦ ?_⟩
  rcases i with _ | _ | i <;> simp

private lemma not_mem_dyckLang_zero : ([.zero] : List Bit) ∉ dyckLang := by
  intro h
  have h1 := (mem_dyckLang_iff.mp h).1
  simp at h1

private lemma not_mem_dyckLang_one : ([.one] : List Bit) ∉ dyckLang := by
  intro h
  have h1 := (mem_dyckLang_iff.mp h).1
  simp at h1

private lemma not_mem_dyckLang_one_zero : ([.one, .zero] : List Bit) ∉ dyckLang := by
  intro h
  have h1 := (mem_dyckLang_iff.mp h).2 1
  simp at h1

private lemma not_mem_dyckLang_one_one : ([.one, .one] : List Bit) ∉ dyckLang := by
  intro h
  have h1 := (mem_dyckLang_iff.mp h).1
  simp at h1

/-- The complement of the binary Dyck language is not accepted by any SFAwtl
(`main.tex:348-356`). -/
theorem dyckLang_compl_not_isSFAwtlLanguage : ¬ IsSFAwtlLanguage dyckLangᶜ := by
  intro hSFA
  rcases isSFAwtlLanguage_iff.mp hSFA with ⟨Q, _, A, hA, hlang⟩
  obtain ⟨hdisj, hsd⟩ := FAwntl.isSFAwtl_iff.mp hA
  obtain ⟨hinit, hsd_step⟩ := FAwntl.isStateDeterministic_iff.mp hsd
  obtain ⟨q₀, hq₀, huniq⟩ := hinit
  have hmem : ∀ w, w ∉ dyckLang ↔ A.AcceptsFrom q₀ w := by
    intro w
    change w ∈ dyckLangᶜ ↔ _
    rw [← hlang, FAwntl.mem_language_of_unique_initial hq₀ huniq]
  have hq₀_not_acc : q₀ ∉ A.accept := by
    intro hacc
    have hnil : ([] : List Bit) ∉ dyckLang :=
      (hmem []).mpr (FAwntl.acceptsFrom_nil_iff.mpr hacc)
    exact hnil (mem_dyckLang_iff.mpr ⟨by simp, fun i ↦ by simp⟩)
  by_cases h0 : Bit.zero ∈ A.tau q₀
  · by_cases h1 : Bit.one ∈ A.tau q₀
    · have hacc : A.AcceptsFrom q₀ [.zero] := (hmem [.zero]).mp not_mem_dyckLang_zero
      exact hq₀_not_acc ((FAwntl.acceptsFrom_of_forall_mem_tau_iff hdisj (by simpa)).mp hacc)
    · have hacc : A.AcceptsFrom q₀ [.one] := (hmem [.one]).mp not_mem_dyckLang_one
      obtain ⟨q₁, _, hs, -⟩ :=
        (FAwntl.acceptsFrom_iff_exists_step ⟨Bit.one, List.mem_cons_self, h1⟩).mp hacc
      rcases FAwntl.step_iff.mp hs with ⟨u, _, x, hu, hδ, hw, -⟩
      have hu_nil : u = [] := by
        cases u with
        | nil => rfl
        | cons y _ =>
          simp only [List.cons_append, List.cons.injEq] at hw
          rcases hw with ⟨rfl, -⟩
          exact absurd (hu .one List.mem_cons_self) h1
      subst hu_nil
      simp only [List.nil_append, List.cons.injEq] at hw
      rcases hw with ⟨rfl, -⟩
      have hs01 : A.Step (q₀, [.zero, .one]) (q₁, [.zero]) :=
        FAwntl.step_iff.mpr ⟨[.zero], [], .one, by simpa, hδ, rfl, rfl⟩
      have hs10 : A.Step (q₀, [.one, .zero]) (q₁, [.zero]) :=
        FAwntl.step_iff.mpr ⟨[], [.zero], .one, by simp, hδ, rfl, rfl⟩
      have hiff : A.AcceptsFrom q₀ [.zero, .one] ↔ A.AcceptsFrom q₀ [.one, .zero] :=
        (FAwntl.acceptsFrom_step_iff hdisj hsd.isDeterministic hs01).trans
          (FAwntl.acceptsFrom_step_iff hdisj hsd.isDeterministic hs10).symm
      exact ((hmem [.zero, .one]).mpr
        (hiff.mpr ((hmem [.one, .zero]).mp not_mem_dyckLang_one_zero))) mem_dyckLang_zero_one
  · by_cases h1 : Bit.one ∈ A.tau q₀
    · have hacc : A.AcceptsFrom q₀ [.zero] := (hmem [.zero]).mp not_mem_dyckLang_zero
      obtain ⟨q₁, _, hs, -⟩ :=
        (FAwntl.acceptsFrom_iff_exists_step ⟨Bit.zero, List.mem_cons_self, h0⟩).mp hacc
      rcases FAwntl.step_iff.mp hs with ⟨u, _, x, hu, hδ, hw, -⟩
      have hu_nil : u = [] := by
        cases u with
        | nil => rfl
        | cons y _ =>
          simp only [List.cons_append, List.cons.injEq] at hw
          rcases hw with ⟨rfl, -⟩
          exact absurd (hu .zero List.mem_cons_self) h0
      subst hu_nil
      simp only [List.nil_append, List.cons.injEq] at hw
      rcases hw with ⟨rfl, -⟩
      have hs01 : A.Step (q₀, [.zero, .one]) (q₁, [.one]) :=
        FAwntl.step_iff.mpr ⟨[], [.one], .zero, by simp, hδ, rfl, rfl⟩
      have hs10 : A.Step (q₀, [.one, .zero]) (q₁, [.one]) :=
        FAwntl.step_iff.mpr ⟨[.one], [], .zero, by simpa, hδ, rfl, rfl⟩
      have hiff : A.AcceptsFrom q₀ [.zero, .one] ↔ A.AcceptsFrom q₀ [.one, .zero] :=
        (FAwntl.acceptsFrom_step_iff hdisj hsd.isDeterministic hs01).trans
          (FAwntl.acceptsFrom_step_iff hdisj hsd.isDeterministic hs10).symm
      exact ((hmem [.zero, .one]).mpr
        (hiff.mpr ((hmem [.one, .zero]).mp not_mem_dyckLang_one_zero))) mem_dyckLang_zero_one
    · have hacc0 : A.AcceptsFrom q₀ [.zero] := (hmem [.zero]).mp not_mem_dyckLang_zero
      have hacc1 : A.AcceptsFrom q₀ [.one] := (hmem [.one]).mp not_mem_dyckLang_one
      obtain ⟨q₁, _, hs0, -⟩ :=
        (FAwntl.acceptsFrom_iff_exists_step ⟨Bit.zero, List.mem_cons_self, h0⟩).mp hacc0
      obtain ⟨q₂, _, hs1, -⟩ :=
        (FAwntl.acceptsFrom_iff_exists_step ⟨Bit.one, List.mem_cons_self, h1⟩).mp hacc1
      rcases FAwntl.step_iff.mp hs0 with ⟨u0, _, x0, hu0, hδ0, hw0, -⟩
      rcases FAwntl.step_iff.mp hs1 with ⟨u1, _, x1, hu1, hδ1, hw1, -⟩
      have hu0_nil : u0 = [] := by
        cases u0 with
        | nil => rfl
        | cons y _ =>
          simp only [List.cons_append, List.cons.injEq] at hw0
          rcases hw0 with ⟨rfl, -⟩
          exact absurd (hu0 .zero List.mem_cons_self) h0
      have hu1_nil : u1 = [] := by
        cases u1 with
        | nil => rfl
        | cons y _ =>
          simp only [List.cons_append, List.cons.injEq] at hw1
          rcases hw1 with ⟨rfl, -⟩
          exact absurd (hu1 .one List.mem_cons_self) h1
      subst hu0_nil hu1_nil
      simp only [List.nil_append, List.cons.injEq] at hw0 hw1
      rcases hw0 with ⟨rfl, -⟩
      rcases hw1 with ⟨rfl, -⟩
      have hq12 : q₁ = q₂ := hsd_step q₀ .zero .one q₁ q₂ hδ0 hδ1
      subst hq12
      have hs01 : A.Step (q₀, [.zero, .one]) (q₁, [.one]) :=
        FAwntl.step_iff.mpr ⟨[], [.one], .zero, by simp, hδ0, rfl, rfl⟩
      have hs11 : A.Step (q₀, [.one, .one]) (q₁, [.one]) :=
        FAwntl.step_iff.mpr ⟨[], [.one], .one, by simp, hδ1, rfl, rfl⟩
      have hiff : A.AcceptsFrom q₀ [.zero, .one] ↔ A.AcceptsFrom q₀ [.one, .one] :=
        (FAwntl.acceptsFrom_step_iff hdisj hsd.isDeterministic hs01).trans
          (FAwntl.acceptsFrom_step_iff hdisj hsd.isDeterministic hs11).symm
      exact ((hmem [.zero, .one]).mpr
        (hiff.mpr ((hmem [.one, .one]).mp not_mem_dyckLang_one_one))) mem_dyckLang_zero_one

/-- Proposition 4 (`main.tex:343-357`): the language class accepted by SFAwtl is not closed
under complement. -/
theorem sfawtl_not_closed_under_compl :
    ∃ L : Language Bit, IsSFAwtlLanguage L ∧ ¬ IsSFAwtlLanguage Lᶜ :=
  ⟨dyckLang, dyckLang_isSFAwtlLanguage, dyckLang_compl_not_isSFAwtlLanguage⟩

end Proposition4

/-! ### Proposition 5: SFAwtl is not closed under concatenation (`main.tex:360-377`) -/

section Proposition5

private lemma mem_concat_aOrAAA_singleB_iff {w : List Letter2} :
    w ∈ aOrAAALang * singleBLang ↔ w = [.a, .b] ∨ w = [.a, .a, .a, .b] := by
  rw [Language.mem_mul]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    rw [mem_aOrAAALang_iff] at hu
    rw [mem_singleBLang_iff] at hv
    subst hv
    rcases hu with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨[.a], Or.inl rfl, [.b], rfl, rfl⟩
    · exact ⟨[.a, .a, .a], Or.inr rfl, [.b], rfl, rfl⟩

/-- The concatenation `{a, aaa} · {b} = {ab, aaab}` is not accepted by any SFAwtl
(`main.tex:364-376`). -/
theorem abOrAAABLang_not_isSFAwtlLanguage : ¬ IsSFAwtlLanguage (aOrAAALang * singleBLang) := by
  intro hSFA
  rcases isSFAwtlLanguage_iff.mp hSFA with ⟨Q, _, A, hA, hlang⟩
  obtain ⟨hdisj, hsd⟩ := FAwntl.isSFAwtl_iff.mp hA
  obtain ⟨hinit, hsd_step⟩ := FAwntl.isStateDeterministic_iff.mp hsd
  obtain ⟨q₀, hq₀, huniq⟩ := hinit
  have hmem : ∀ w, (w = [.a, .b] ∨ w = [.a, .a, .a, .b]) ↔ A.AcceptsFrom q₀ w := by
    intro w
    rw [← mem_concat_aOrAAA_singleB_iff, ← hlang, FAwntl.mem_language_of_unique_initial hq₀ huniq]
  have hq₀_not_acc : q₀ ∉ A.accept := by
    intro hacc
    have hnil := (hmem []).mpr (FAwntl.acceptsFrom_nil_iff.mpr hacc)
    rcases hnil with h | h <;> cases h
  by_cases ha0 : Letter2.a ∈ A.tau q₀
  · by_cases hb0 : Letter2.b ∈ A.tau q₀
    · have hacc : A.AcceptsFrom q₀ [.a, .b] := (hmem [.a, .b]).mp (Or.inl rfl)
      have htau : ∀ x ∈ ([.a, .b] : List Letter2), x ∈ A.tau q₀ := by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> assumption
      exact hq₀_not_acc ((FAwntl.acceptsFrom_of_forall_mem_tau_iff hdisj htau).mp hacc)
    · have hacc : A.AcceptsFrom q₀ [.a, .b] := (hmem [.a, .b]).mp (Or.inl rfl)
      obtain ⟨q₁, _, hs, -⟩ :=
        (FAwntl.acceptsFrom_iff_exists_step ⟨Letter2.b, by simp, hb0⟩).mp hacc
      rcases (FAwntl.step_iff_first_visible hdisj).mp hs with ⟨u, v, x, hu, hx, hδ, hw, -⟩
      have hx_eq : x = .b := by
        cases x with
        | a => exact absurd ha0 hx
        | b => rfl
      subst hx_eq
      have hs_ab : A.Step (q₀, [.a, .b]) (q₁, [.a]) :=
        FAwntl.step_iff.mpr ⟨[.a], [], .b, by simpa, hδ, rfl, rfl⟩
      have hs_ba : A.Step (q₀, [.b, .a]) (q₁, [.a]) :=
        FAwntl.step_iff.mpr ⟨[], [.a], .b, by simp, hδ, rfl, rfl⟩
      have hiff : A.AcceptsFrom q₀ [.a, .b] ↔ A.AcceptsFrom q₀ [.b, .a] :=
        (FAwntl.acceptsFrom_step_iff hdisj hsd.isDeterministic hs_ab).trans
          (FAwntl.acceptsFrom_step_iff hdisj hsd.isDeterministic hs_ba).symm
      have hba := (hmem [.b, .a]).mpr (hiff.mp hacc)
      rcases hba with h | h <;> cases h
  · have hacc_ab : A.AcceptsFrom q₀ [.a, .b] := (hmem [.a, .b]).mp (Or.inl rfl)
    obtain ⟨q₁, _, hs₀, -⟩ :=
      (FAwntl.acceptsFrom_iff_exists_step ⟨Letter2.a, List.mem_cons_self, ha0⟩).mp hacc_ab
    rcases (FAwntl.step_iff_first_visible hdisj).mp hs₀ with ⟨u₀, _, x₀, hu₀, -, hδ₀, hw₀, -⟩
    have hu₀_nil : u₀ = [] := by
      cases u₀ with
      | nil => rfl
      | cons y _ =>
        simp only [List.cons_append, List.cons.injEq] at hw₀
        rcases hw₀ with ⟨rfl, -⟩
        exact absurd (hu₀ .a List.mem_cons_self) ha0
    subst hu₀_nil
    simp only [List.nil_append, List.cons.injEq] at hw₀
    rcases hw₀ with ⟨rfl, -⟩
    have hq₁_iff : ∀ w, A.AcceptsFrom q₁ w ↔ (.a :: w = [.a, .b] ∨ .a :: w = [.a, .a, .a, .b]) := by
      intro w
      have hstep : A.Step (q₀, .a :: w) (q₁, w) :=
        FAwntl.step_iff.mpr ⟨[], w, .a, by simp, hδ₀, rfl, rfl⟩
      rw [← FAwntl.acceptsFrom_step_iff hdisj hsd.isDeterministic hstep, ← hmem]
    have hq₁_not_acc : q₁ ∉ A.accept := by
      intro hacc
      have h := (hq₁_iff []).mp (FAwntl.acceptsFrom_nil_iff.mpr hacc)
      rcases h with h | h <;> cases h
    have hq₁_b : A.AcceptsFrom q₁ [.b] := (hq₁_iff [.b]).mpr (Or.inl rfl)
    have hq₁_aab : A.AcceptsFrom q₁ [.a, .a, .b] := (hq₁_iff [.a, .a, .b]).mpr (Or.inr rfl)
    by_cases hb1 : Letter2.b ∈ A.tau q₁
    · exact hq₁_not_acc ((FAwntl.acceptsFrom_of_forall_mem_tau_iff hdisj (by simpa)).mp hq₁_b)
    · by_cases ha1 : Letter2.a ∈ A.tau q₁
      · obtain ⟨q₂, _, hs₁, -⟩ :=
          (FAwntl.acceptsFrom_iff_exists_step ⟨Letter2.b, by simp, hb1⟩).mp hq₁_aab
        rcases (FAwntl.step_iff_first_visible hdisj).mp hs₁ with ⟨_, _, x₁, -, hx₁, hδ₁, -, -⟩
        have hx₁_eq : x₁ = .b := by
          cases x₁ with
          | a => exact absurd ha1 hx₁
          | b => rfl
        subst hx₁_eq
        have hs_aab : A.Step (q₁, [.a, .a, .b]) (q₂, [.a, .a]) :=
          FAwntl.step_iff.mpr ⟨[.a, .a], [], .b,
            fun y hy ↦ by
              rcases List.mem_cons.mp hy with rfl | hy'
              · exact ha1
              · exact (List.mem_singleton.mp hy') ▸ ha1,
            hδ₁, rfl, rfl⟩
        have hs_baa : A.Step (q₁, [.b, .a, .a]) (q₂, [.a, .a]) :=
          FAwntl.step_iff.mpr ⟨[], [.a, .a], .b, by simp, hδ₁, rfl, rfl⟩
        have hiff : A.AcceptsFrom q₁ [.a, .a, .b] ↔ A.AcceptsFrom q₁ [.b, .a, .a] :=
          (FAwntl.acceptsFrom_step_iff hdisj hsd.isDeterministic hs_aab).trans
            (FAwntl.acceptsFrom_step_iff hdisj hsd.isDeterministic hs_baa).symm
        have hbaa := (hq₁_iff [.b, .a, .a]).mp (hiff.mp hq₁_aab)
        rcases hbaa with h | h <;> cases h
      · obtain ⟨q₂, w₂, hs_b, hacc_b⟩ :=
          (FAwntl.acceptsFrom_iff_exists_step ⟨Letter2.b, List.mem_cons_self, hb1⟩).mp hq₁_b
        rcases FAwntl.step_iff.mp hs_b with ⟨ub, vb, xb, hub, hδb, hwb, hw2b⟩
        have hub_nil : ub = [] := by
          cases ub with
          | nil => rfl
          | cons y _ =>
            simp only [List.cons_append, List.cons.injEq] at hwb
            rcases hwb with ⟨rfl, -⟩
            exact absurd (hub .b List.mem_cons_self) hb1
        subst hub_nil
        simp only [List.nil_append, List.cons.injEq] at hwb
        rcases hwb with ⟨rfl, rfl⟩
        simp only [List.nil_append] at hw2b
        subst hw2b
        have hq₂_acc : q₂ ∈ A.accept := FAwntl.acceptsFrom_nil_iff.mp hacc_b
        obtain ⟨q₂', _, hs_a, -⟩ :=
          (FAwntl.acceptsFrom_iff_exists_step ⟨Letter2.a, List.mem_cons_self, ha1⟩).mp hq₁_aab
        rcases FAwntl.step_iff.mp hs_a with ⟨ua, _, xa, hua, hδa, hwa, -⟩
        have hua_nil : ua = [] := by
          cases ua with
          | nil => rfl
          | cons y _ =>
            simp only [List.cons_append, List.cons.injEq] at hwa
            rcases hwa with ⟨rfl, -⟩
            exact absurd (hua .a List.mem_cons_self) ha1
        subst hua_nil
        simp only [List.nil_append, List.cons.injEq] at hwa
        rcases hwa with ⟨rfl, -⟩
        have hq2_eq : q₂' = q₂ := hsd_step q₁ .a .b q₂' q₂ hδa hδb
        rw [hq2_eq] at hδa
        have hstep_a : A.Step (q₁, [.a]) (q₂, []) :=
          FAwntl.step_iff.mpr ⟨[], [], .a, by simp, hδa, rfl, rfl⟩
        have hq₁_a : A.AcceptsFrom q₁ [.a] :=
          (FAwntl.acceptsFrom_nil_iff.mpr hq₂_acc).of_step hstep_a
        have haa := (hq₁_iff [.a]).mp hq₁_a
        rcases haa with h | h <;> cases h

/-- Proposition 5 (`main.tex:360-377`): the language class accepted by SFAwtl is not closed
under concatenation. -/
theorem sfawtl_not_closed_under_concat :
    ∃ (L₁ L₂ : Language Letter2),
      IsSFAwtlLanguage L₁ ∧ IsSFAwtlLanguage L₂ ∧ ¬ IsSFAwtlLanguage (L₁ * L₂) :=
  ⟨aOrAAALang, singleBLang, aOrAAALang_isSFAwtlLanguage, singleBLang_isSFAwtlLanguage,
    abOrAAABLang_not_isSFAwtlLanguage⟩

end Proposition5

end Papers.arxiv_2309_02759
