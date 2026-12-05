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

public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Papers.arxiv_2309_02759.BenchmarkLanguages
import Mathlib.Data.List.Count
import Mathlib.Tactic.FinCases

/-!
# State-Deterministic Finite Automata with Translucent Letters: Examples 2–3 and Proposition 1

This module formalizes Examples 2 and 3 and Proposition 1 from Section 3 of Benedek Nagy,
*"State-deterministic Finite Automata with Translucent Letters and Finite Automata with
Nondeterministically Translucent Letters"* (`arXiv:2309.02759`, `main.tex:263-309`).

## Main definitions

* `Papers.arxiv_2309_02759.dyckLang`, `dyckAutomaton`: the binary Dyck language (bridged to
  Mathlib's `DyckWord`) and the 2-state SFAwtl accepting it (Example 2, `main.tex:277-287`).
* `Papers.arxiv_2309_02759.ex3Automaton`, `adcbStarLang`: the 4-state SFAwtl accepting a
  non-context-free language whose intersection with `a^* d^* c^* b^*` is `{a^n d^n c^n b^n}`
  (Example 3, `main.tex:289-303`).

## Main results

* `Papers.arxiv_2309_02759.dyckLang_isSFAwtlLanguage`: Example 2 (`main.tex:277-287`).
* `Papers.arxiv_2309_02759.ex3Automaton_language_inf_adcbStar` and
  `ex3Automaton_language_not_isContextFree`: Example 3 (`main.tex:289-303`).
* `Papers.arxiv_2309_02759.sfawtl_not_closed_under_inter_regular`: Proposition 1
  (`main.tex:307-309`).
-/

public section

namespace Papers.arxiv_2309_02759

/-- Split a list containing `b` at its first occurrence of `b`. -/
theorem split_first_mem {α : Type*} (b : α) :
    ∀ {w : List α}, b ∈ w → ∃ u v, w = u ++ b :: v ∧ ∀ x ∈ u, x ≠ b := by
  classical
  intro w
  induction w with
  | nil => simp
  | cons x xs ih =>
    intro hmem
    by_cases hxb : x = b
    · subst hxb
      exact ⟨[], xs, rfl, by simp⟩
    · rcases List.mem_cons.mp hmem with rfl | hxs
      · exact absurd rfl hxb
      · obtain ⟨u, v, rfl, hu⟩ := ih hxs
        refine ⟨x :: u, v, rfl, fun y hy ↦ ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hxb
        · exact hu y hy'

/-! ### Example 2: The Dyck language over `{0, 1}` (`main.tex:277-287`) -/

section Example2

/-- Map binary bracket symbols `0, 1` to Mathlib's `DyckStep.U, DyckStep.D`. -/
def bitToDyckStep : Bit → DyckStep
  | .zero => .U
  | .one => .D

/-- `bitToDyckStep` is injective. -/
theorem bitToDyckStep_injective : Function.Injective bitToDyckStep := by
  intro x y h
  cases x <;> cases y <;> simp [bitToDyckStep] at h ⊢

/-- The Dyck language over `{0, 1}`, where `0` is an opening bracket and `1` is a closing
bracket (`main.tex:286`). -/
def dyckLang : Language Bit :=
  { w | w.count .zero = w.count .one ∧
        ∀ i : ℕ, (w.take i).count .one ≤ (w.take i).count .zero }

/-- Membership characterization of `dyckLang`. -/
theorem mem_dyckLang_iff {w : List Bit} :
    w ∈ dyckLang ↔
      w.count .zero = w.count .one ∧
      ∀ i : ℕ, (w.take i).count .one ≤ (w.take i).count .zero :=
  Iff.rfl

/-- `dyckLang` corresponds bijectively to Mathlib's `DyckWord` via `bitToDyckStep`. -/
theorem mem_dyckLang_iff_exists_dyckWord {w : List Bit} :
    w ∈ dyckLang ↔ ∃ d : DyckWord, d.toList = w.map bitToDyckStep := by
  have hcntU : ∀ l : List Bit, (l.map bitToDyckStep).count .U = l.count .zero := fun l ↦
    List.count_map_of_injective l bitToDyckStep bitToDyckStep_injective .zero
  have hcntD : ∀ l : List Bit, (l.map bitToDyckStep).count .D = l.count .one := fun l ↦
    List.count_map_of_injective l bitToDyckStep bitToDyckStep_injective .one
  constructor
  · rintro ⟨heq, hpref⟩
    refine ⟨⟨w.map bitToDyckStep, ?_, ?_⟩, rfl⟩
    · rw [hcntU, hcntD]
      exact heq
    · intro i
      rw [← List.map_take, hcntD, hcntU]
      exact hpref i
  · rintro ⟨d, hd⟩
    refine ⟨?_, ?_⟩
    · have h := d.count_U_eq_count_D
      rw [hd, hcntU, hcntD] at h
      exact h
    · intro i
      have h := d.count_D_le_count_U i
      rw [hd, ← List.map_take, hcntD, hcntU] at h
      exact h

/-- The 2-state SFAwtl from Example 2 (`main.tex:277-287`) accepting the Dyck language over
`{0, 1}`. Here `false` encodes `q₀` and `true` encodes `q₁`. -/
def dyckAutomaton : FAwntl Bool Bit where
  tau q := match q with
    | false => ∅
    | true => {.zero}
  initial := {false}
  accept := {false}
  delta q x := match q, x with
    | false, .zero => {true}
    | true, .one => {false}
    | _, _ => ∅

/-- `dyckAutomaton` is an SFAwtl (`main.tex:285`). -/
theorem dyckAutomaton_isSFAwtl : dyckAutomaton.IsSFAwtl := by
  rw [FAwntl.isSFAwtl_iff, FAwntl.isDisjoint_iff, FAwntl.isStateDeterministic_iff]
  refine ⟨?_, ⟨false, Set.mem_singleton _, fun _ h ↦ h⟩, ?_⟩
  · intro q x hx
    cases q <;> cases x <;> simp [dyckAutomaton] at hx ⊢
  · intro q x y p₁ p₂ hp₁ hp₂
    cases q <;> cases x <;> cases y <;> simp [dyckAutomaton] at hp₁ hp₂
    all_goals exact hp₁.trans hp₂.symm

/-- `dyckAutomaton` accepts precisely `dyckLang` (`main.tex:286`). -/
theorem dyckAutomaton_language : dyckAutomaton.language = dyckLang := by
  ext w
  rw [FAwntl.mem_language_of_unique_initial (q₀ := false) (Set.mem_singleton _) (fun _ h ↦ h),
    mem_dyckLang_iff]
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    constructor
    · intro hacc
      cases w with
      | nil => simp
      | cons x v =>
        have hvis : ∃ y ∈ x :: v, y ∉ dyckAutomaton.tau false :=
          ⟨x, List.mem_cons_self, by simp [dyckAutomaton]⟩
        obtain ⟨q₁, w₁, hs₁, hacc₁⟩ := (FAwntl.acceptsFrom_iff_exists_step hvis).mp hacc
        rcases FAwntl.step_iff.mp hs₁ with ⟨u₀, v₀, b₀, hu₀, hδ₀, hw₀, hw₁⟩
        have hu₀_nil : u₀ = [] := by
          cases u₀ with
          | nil => rfl
          | cons y _ => exact False.elim (hu₀ y List.mem_cons_self)
        subst hu₀_nil
        have hb₀ : b₀ = .zero ∧ q₁ = true := by
          cases b₀ with
          | zero => exact ⟨rfl, hδ₀⟩
          | one => simp [dyckAutomaton] at hδ₀
        rcases hb₀ with ⟨rfl, rfl⟩
        simp only [List.nil_append, List.cons.injEq] at hw₀
        rcases hw₀ with ⟨rfl, rfl⟩
        simp only [List.nil_append] at hw₁
        subst hw₁
        rcases FAwntl.acceptsFrom_iff.mp hacc₁ with ⟨c, hsteps₁, hacc_c⟩
        rcases Relation.ReflTransGen.cases_head hsteps₁ with rfl | ⟨⟨q₂, w₂⟩, hs₂, hrest₂⟩
        · exact absurd (FAwntl.isAcceptingConfig_iff.mp hacc_c).1 (by simp [dyckAutomaton])
        · rcases FAwntl.step_iff.mp hs₂ with ⟨u, v', b₁, hu, hδ₁, hv_eq, hw₂_eq⟩
          have hb₁ : b₁ = .one ∧ q₂ = false := by
            cases b₁ with
            | zero => simp [dyckAutomaton] at hδ₁
            | one => exact ⟨rfl, hδ₁⟩
          rcases hb₁ with ⟨rfl, rfl⟩
          dsimp only at hv_eq hw₂_eq
          subst hv_eq hw₂_eq
          have hu_zero : ∀ y ∈ u, y = .zero := fun y hy ↦ hu y hy
          have hsub : (u ++ v').count .zero = (u ++ v').count .one ∧
              ∀ i : ℕ, ((u ++ v').take i).count .one ≤ ((u ++ v').take i).count .zero :=
            (ih (u ++ v').length (by simp [← hn]; omega) (u ++ v') rfl).mp
              (FAwntl.acceptsFrom_iff.mpr ⟨c, hrest₂, hacc_c⟩)
          refine ⟨?_, ?_⟩
          · have h1 : (.zero :: (u ++ .one :: v')).count .zero = (u ++ v').count .zero + 1 := by
              simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, List.count_append,
                reduceCtorEq, beq_iff_eq, Nat.add_zero]
            have h2 : (.zero :: (u ++ .one :: v')).count .one = (u ++ v').count .one + 1 := by
              simp only [List.count_cons, reduceCtorEq, beq_iff_eq, ↓reduceIte, Nat.add_zero,
                List.count_append]
              omega
            omega
          · intro i
            by_cases hi : i ≤ u.length + 1
            · have hall_zero : ∀ y ∈ (.zero :: (u ++ .one :: v')).take i, y = .zero := by
                intro y hy
                cases i with
                | zero => simp at hy
                | succ i' =>
                  rw [List.take_succ_cons] at hy
                  rcases List.mem_cons.mp hy with rfl | hy'
                  · rfl
                  · have htake : (u ++ .one :: v').take i' = u.take i' :=
                      List.take_append_of_le_length (by omega)
                    rw [htake] at hy'
                    exact hu_zero y (List.mem_of_mem_take hy')
              have hc1 : ((.zero :: (u ++ .one :: v')).take i).count .one = 0 :=
                List.count_eq_zero.mpr fun hmem ↦ by cases hall_zero .one hmem
              omega
            · push Not at hi
              let j := i - (u.length + 2)
              have hi_eq : i = (u.length + 1) + (j + 1) := by omega
              have htake1 : (.zero :: (u ++ .one :: v')).take i =
                  .zero :: u ++ .one :: v'.take j := by
                rw [hi_eq, show (u.length + 1) + (j + 1) = (u.length + (j + 1)) + 1 by omega,
                  List.take_succ_cons, List.take_append,
                  List.take_of_length_le (by omega),
                  show u.length + (j + 1) - u.length = j + 1 by omega,
                  List.take_succ_cons, List.cons_append]
              have htake2 : (u ++ v').take (u.length + j) = u ++ v'.take j := by
                rw [List.take_append, List.take_of_length_le (by omega),
                  show u.length + j - u.length = j by omega]
              have hpref := hsub.2 (u.length + j)
              rw [htake2] at hpref
              rw [htake1]
              simp only [List.cons_append, List.count_cons, beq_self_eq_true, ↓reduceIte,
                reduceCtorEq, beq_iff_eq, Nat.add_zero, List.count_append] at hpref ⊢
              omega
    · rintro ⟨hcnt, hpref⟩
      cases w with
      | nil =>
        exact FAwntl.acceptsFrom_of_isAcceptingConfig (by simp [dyckAutomaton]) (by simp)
      | cons x v =>
        have hx : x = .zero := by
          cases x with
          | zero => rfl
          | one =>
            have h1 := hpref 1
            simp at h1
        subst hx
        have hone_mem : Bit.one ∈ v := by
          have hpos : 0 < v.count .one := by
            simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, reduceCtorEq, beq_iff_eq,
              Nat.add_zero] at hcnt
            omega
          exact List.count_pos_iff.mp hpos
        obtain ⟨u, v', rfl, hu⟩ := split_first_mem Bit.one hone_mem
        have hu_zero : ∀ y ∈ u, y = .zero := by
          intro y hy
          cases y with
          | zero => rfl
          | one => exact absurd rfl (hu .one hy)
        have hstep1 : dyckAutomaton.Step (false, .zero :: (u ++ .one :: v'))
            (true, u ++ .one :: v') :=
          FAwntl.step_iff.mpr ⟨[], u ++ .one :: v', .zero, by simp, Set.mem_singleton _, rfl, rfl⟩
        have hstep2 : dyckAutomaton.Step (true, u ++ .one :: v') (false, u ++ v') :=
          FAwntl.step_iff.mpr ⟨u, v', .one, fun y hy ↦ hu_zero y hy, Set.mem_singleton _, rfl, rfl⟩
        have hsub : (u ++ v').count .zero = (u ++ v').count .one ∧
            ∀ k : ℕ, ((u ++ v').take k).count .one ≤ ((u ++ v').take k).count .zero := by
          refine ⟨?_, ?_⟩
          · simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, reduceCtorEq, beq_iff_eq,
              Nat.add_zero, List.count_append] at hcnt ⊢
            omega
          · intro k
            by_cases hk : k ≤ u.length
            · have htake : (u ++ v').take k = u.take k := List.take_append_of_le_length hk
              rw [htake]
              have hc1 : (u.take k).count .one = 0 :=
                List.count_eq_zero.mpr fun hmem ↦ by
                  cases hu_zero .one (List.mem_of_mem_take hmem)
              omega
            · push Not at hk
              let j := k - u.length
              have hk_eq : k = u.length + j := by omega
              have htake1 : (u ++ v').take k = u ++ v'.take j := by
                rw [hk_eq, List.take_append, List.take_of_length_le (by omega),
                  show u.length + j - u.length = j by omega]
              have htake2 : (.zero :: (u ++ .one :: v')).take (u.length + j + 2) =
                  .zero :: u ++ .one :: v'.take j := by
                rw [show u.length + j + 2 = (u.length + (j + 1)) + 1 by omega,
                  List.take_succ_cons, List.take_append, List.take_of_length_le (by omega),
                  show u.length + (j + 1) - u.length = j + 1 by omega,
                  List.take_succ_cons, List.cons_append]
              have hp := hpref (u.length + j + 2)
              rw [htake2] at hp
              rw [htake1]
              simp only [List.cons_append, List.count_cons, beq_self_eq_true, ↓reduceIte,
                reduceCtorEq, beq_iff_eq, Nat.add_zero, List.count_append] at hp ⊢
              omega
        have hacc' : dyckAutomaton.AcceptsFrom false (u ++ v') :=
          (ih (u ++ v').length (by simp [← hn]; omega) (u ++ v') rfl).mpr hsub
        exact (hacc'.of_step hstep2).of_step hstep1

/-- Example 2 (`main.tex:277-287`): the binary Dyck language is accepted by an SFAwtl. -/
theorem dyckLang_isSFAwtlLanguage : IsSFAwtlLanguage dyckLang :=
  isSFAwtlLanguage_iff.mpr
    ⟨Bool, inferInstance, dyckAutomaton, dyckAutomaton_isSFAwtl, dyckAutomaton_language⟩

end Example2

/-! ### Example 3 and Proposition 1 (`main.tex:289-309`) -/

section Example3

/-- The 4-state SFAwtl from Example 3 (`main.tex:289-303`) over `{a, b, c, d}`. -/
def ex3Automaton : FAwntl (Fin 4) Letter4 where
  tau q := match q with
    | 0 => ∅
    | 1 => {.a, .c, .d}
    | 2 => {.a, .b, .d}
    | 3 => {.a, .b, .c}
  initial := {0}
  accept := {0}
  delta q x := match q, x with
    | 0, .a => {1}
    | 1, .b => {2}
    | 2, .c => {3}
    | 3, .d => {0}
    | _, _ => ∅

/-- `ex3Automaton` is an SFAwtl (`main.tex:300`). -/
theorem ex3Automaton_isSFAwtl : ex3Automaton.IsSFAwtl := by
  rw [FAwntl.isSFAwtl_iff, FAwntl.isDisjoint_iff, FAwntl.isStateDeterministic_iff]
  refine ⟨?_, ⟨0, Set.mem_singleton _, fun _ h ↦ h⟩, ?_⟩
  · intro q x hx
    fin_cases q <;> cases x <;> simp [ex3Automaton] at hx ⊢
  · intro q x y p₁ p₂ hp₁ hp₂
    fin_cases q <;> cases x <;> cases y <;> simp [ex3Automaton] at hp₁ hp₂
    all_goals exact hp₁.trans hp₂.symm

/-- The language of `ex3Automaton` is an SFAwtl language. -/
theorem ex3Automaton_language_isSFAwtlLanguage : IsSFAwtlLanguage ex3Automaton.language :=
  isSFAwtlLanguage_iff.mpr ⟨Fin 4, inferInstance, ex3Automaton, ex3Automaton_isSFAwtl, rfl⟩

/-- The regular language `a^* d^* c^* b^*` over `{a, b, c, d}` (`main.tex:301`). -/
def adcbStarLang : Language Letter4 :=
  { w | ∃ na nd nc nb : ℕ,
      w = List.replicate na .a ++ List.replicate nd .d ++
          List.replicate nc .c ++ List.replicate nb .b }

/-- Membership characterization of `adcbStarLang`. -/
theorem mem_adcbStarLang_iff {w : List Letter4} :
    w ∈ adcbStarLang ↔
      ∃ na nd nc nb : ℕ,
        w = List.replicate na .a ++ List.replicate nd .d ++
            List.replicate nc .c ++ List.replicate nb .b :=
  Iff.rfl

/-- `adcbStarLang` is regular (`main.tex:301`). -/
theorem adcbStarLang_isRegular : adcbStarLang.IsRegular := by
  let M : DFA Letter4 (Fin 5) :=
    { start := 0
      accept := {0, 1, 2, 3}
      step := fun q x ↦
        match q, x with
        | 0, .a => 0
        | 0, .d => 1
        | 0, .c => 2
        | 0, .b => 3
        | 1, .d => 1
        | 1, .c => 2
        | 1, .b => 3
        | 2, .c => 2
        | 2, .b => 3
        | 3, .b => 3
        | _, _ => 4 }
  have hdead : ∀ w : List Letter4, M.evalFrom 4 w = 4 := by
    intro w
    induction w with
    | nil => rfl
    | cons x v ih =>
      rw [DFA.evalFrom_cons]
      have hst : M.step 4 x = 4 := by cases x <;> rfl
      rw [hst, ih]
  have hq3 : ∀ w : List Letter4, M.evalFrom 3 w ∈ M.accept ↔ ∃ nb, w = List.replicate nb .b := by
    intro w
    induction w with
    | nil =>
      refine ⟨fun _ ↦ ⟨0, rfl⟩, fun _ ↦ by simp [M]⟩
    | cons x v ih =>
      rw [DFA.evalFrom_cons]
      cases x with
      | b =>
        change M.evalFrom 3 v ∈ M.accept ↔ _
        rw [ih]
        constructor
        · rintro ⟨nb, rfl⟩
          exact ⟨nb + 1, by simp [List.replicate_succ]⟩
        · rintro ⟨nb, h⟩
          cases nb with
          | zero => simp at h
          | succ nb' =>
            simp only [List.replicate_succ, List.cons.injEq, true_and] at h
            exact ⟨nb', h⟩
      | a | c | d =>
        change M.evalFrom 4 v ∈ M.accept ↔ _
        rw [hdead]
        constructor
        · intro h; simp [M] at h
        · rintro ⟨nb, h⟩; cases nb <;> simp [List.replicate_succ] at h
  have hq2 : ∀ w : List Letter4, M.evalFrom 2 w ∈ M.accept ↔
      ∃ nc nb, w = List.replicate nc .c ++ List.replicate nb .b := by
    intro w
    induction w with
    | nil =>
      refine ⟨fun _ ↦ ⟨0, 0, rfl⟩, fun _ ↦ by simp [M]⟩
    | cons x v ih =>
      rw [DFA.evalFrom_cons]
      cases x with
      | c =>
        change M.evalFrom 2 v ∈ M.accept ↔ _
        rw [ih]
        constructor
        · rintro ⟨nc, nb, rfl⟩
          exact ⟨nc + 1, nb, by simp [List.replicate_succ]⟩
        · rintro ⟨nc, nb, h⟩
          cases nc with
          | zero => cases nb <;> simp [List.replicate_succ] at h
          | succ nc' =>
            simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
            exact ⟨nc', nb, h⟩
      | b =>
        change M.evalFrom 3 v ∈ M.accept ↔ _
        rw [hq3]
        constructor
        · rintro ⟨nb, rfl⟩
          exact ⟨0, nb + 1, by simp [List.replicate_succ]⟩
        · rintro ⟨nc, nb, h⟩
          cases nc with
          | zero =>
            cases nb with
            | zero => simp at h
            | succ nb' =>
              simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
                List.cons.injEq, true_and] at h
              exact ⟨nb', h⟩
          | succ nc' => simp [List.replicate_succ] at h
      | a | d =>
        change M.evalFrom 4 v ∈ M.accept ↔ _
        rw [hdead]
        constructor
        · intro h; simp [M] at h
        · rintro ⟨nc, nb, h⟩; cases nc <;> cases nb <;> simp [List.replicate_succ] at h
  have hq1 : ∀ w : List Letter4, M.evalFrom 1 w ∈ M.accept ↔
      ∃ nd nc nb, w = List.replicate nd .d ++ List.replicate nc .c ++ List.replicate nb .b := by
    intro w
    induction w with
    | nil =>
      refine ⟨fun _ ↦ ⟨0, 0, 0, rfl⟩, fun _ ↦ by simp [M]⟩
    | cons x v ih =>
      rw [DFA.evalFrom_cons]
      cases x with
      | d =>
        change M.evalFrom 1 v ∈ M.accept ↔ _
        rw [ih]
        constructor
        · rintro ⟨nd, nc, nb, rfl⟩
          exact ⟨nd + 1, nc, nb, by simp [List.replicate_succ, List.append_assoc]⟩
        · rintro ⟨nd, nc, nb, h⟩
          cases nd with
          | zero => cases nc <;> cases nb <;> simp [List.replicate_succ] at h
          | succ nd' =>
            simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
            exact ⟨nd', nc, nb, h⟩
      | c =>
        change M.evalFrom 2 v ∈ M.accept ↔ _
        rw [hq2]
        constructor
        · rintro ⟨nc, nb, rfl⟩
          exact ⟨0, nc + 1, nb, by simp [List.replicate_succ]⟩
        · rintro ⟨nd, nc, nb, h⟩
          cases nd with
          | zero =>
            cases nc with
            | zero => cases nb <;> simp [List.replicate_succ] at h
            | succ nc' =>
              simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
                List.cons_append, List.cons.injEq, true_and] at h
              exact ⟨nc', nb, h⟩
          | succ nd' => simp [List.replicate_succ] at h
      | b =>
        change M.evalFrom 3 v ∈ M.accept ↔ _
        rw [hq3]
        constructor
        · rintro ⟨nb, rfl⟩
          exact ⟨0, 0, nb + 1, by simp [List.replicate_succ]⟩
        · rintro ⟨nd, nc, nb, h⟩
          cases nd with
          | zero =>
            cases nc with
            | zero =>
              cases nb with
              | zero => simp at h
              | succ nb' =>
                simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
                  List.cons.injEq, true_and] at h
                exact ⟨nb', h⟩
            | succ nc' => simp [List.replicate_succ] at h
          | succ nd' => simp [List.replicate_succ] at h
      | a =>
        change M.evalFrom 4 v ∈ M.accept ↔ _
        rw [hdead]
        constructor
        · intro h; simp [M] at h
        · rintro ⟨nd, nc, nb, h⟩
          cases nd <;> cases nc <;> cases nb <;> simp [List.replicate_succ] at h
  have hq0 : ∀ w : List Letter4, M.evalFrom 0 w ∈ M.accept ↔ w ∈ adcbStarLang := by
    intro w
    induction w with
    | nil =>
      refine ⟨fun _ ↦ ⟨0, 0, 0, 0, rfl⟩, fun _ ↦ by simp [M]⟩
    | cons x v ih =>
      rw [DFA.evalFrom_cons]
      cases x with
      | a =>
        change M.evalFrom 0 v ∈ M.accept ↔ _
        rw [ih, mem_adcbStarLang_iff]
        constructor
        · rintro ⟨na, nd, nc, nb, rfl⟩
          exact ⟨na + 1, nd, nc, nb, by simp [List.replicate_succ, List.append_assoc]⟩
        · rintro ⟨na, nd, nc, nb, h⟩
          cases na with
          | zero => cases nd <;> cases nc <;> cases nb <;> simp [List.replicate_succ] at h
          | succ na' =>
            simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
            exact ⟨na', nd, nc, nb, h⟩
      | d =>
        change M.evalFrom 1 v ∈ M.accept ↔ _
        rw [hq1, mem_adcbStarLang_iff]
        constructor
        · rintro ⟨nd, nc, nb, rfl⟩
          exact ⟨0, nd + 1, nc, nb, by simp [List.replicate_succ, List.append_assoc]⟩
        · rintro ⟨na, nd, nc, nb, h⟩
          cases na with
          | zero =>
            cases nd with
            | zero => cases nc <;> cases nb <;> simp [List.replicate_succ] at h
            | succ nd' =>
              simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
                List.cons_append, List.cons.injEq, true_and] at h
              exact ⟨nd', nc, nb, h⟩
          | succ na' => simp [List.replicate_succ] at h
      | c =>
        change M.evalFrom 2 v ∈ M.accept ↔ _
        rw [hq2, mem_adcbStarLang_iff]
        constructor
        · rintro ⟨nc, nb, rfl⟩
          exact ⟨0, 0, nc + 1, nb, by simp [List.replicate_succ]⟩
        · rintro ⟨na, nd, nc, nb, h⟩
          cases na with
          | zero =>
            cases nd with
            | zero =>
              cases nc with
              | zero => cases nb <;> simp [List.replicate_succ] at h
              | succ nc' =>
                simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
                  List.cons_append, List.cons.injEq, true_and] at h
                exact ⟨nc', nb, h⟩
            | succ nd' => simp [List.replicate_succ] at h
          | succ na' => simp [List.replicate_succ] at h
      | b =>
        change M.evalFrom 3 v ∈ M.accept ↔ _
        rw [hq3, mem_adcbStarLang_iff]
        constructor
        · rintro ⟨nb, rfl⟩
          exact ⟨0, 0, 0, nb + 1, by simp [List.replicate_succ]⟩
        · rintro ⟨na, nd, nc, nb, h⟩
          cases na with
          | zero =>
            cases nd with
            | zero =>
              cases nc with
              | zero =>
                cases nb with
                | zero => simp at h
                | succ nb' =>
                  simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
                    List.cons.injEq, true_and] at h
                  exact ⟨nb', h⟩
              | succ nc' => simp [List.replicate_succ] at h
            | succ nd' => simp [List.replicate_succ] at h
          | succ na' => simp [List.replicate_succ] at h
  refine ⟨Fin 5, inferInstance, M, ?_⟩
  ext w
  exact hq0 w

/-- Every word accepted by `ex3Automaton` has equal counts of `a`, `b`, `c`, and `d`. -/
private lemma ex3Automaton_counts_eq {w : List Letter4} (hw : w ∈ ex3Automaton.language) :
    w.count .a = w.count .b ∧ w.count .b = w.count .c ∧ w.count .c = w.count .d := by
  rw [FAwntl.mem_language_of_unique_initial (q₀ := (0 : Fin 4)) (Set.mem_singleton _)
    (fun _ h ↦ h)] at hw
  rcases FAwntl.acceptsFrom_iff.mp hw with ⟨⟨qf, wf⟩, hsteps, hacc⟩
  rcases FAwntl.isAcceptingConfig_iff.mp hacc with ⟨hqf, hwf⟩
  have hqf0 : qf = 0 := hqf
  subst hqf0
  have hwf_nil : wf = [] := by
    cases wf with
    | nil => rfl
    | cons x _ => exact False.elim (hwf x List.mem_cons_self)
  subst hwf_nil
  let offA : Fin 4 → ℕ := fun q ↦ match q with | 0 => 0 | _ => 1
  let offB : Fin 4 → ℕ := fun q ↦ match q with | 0 => 0 | 1 => 0 | _ => 1
  let offC : Fin 4 → ℕ := fun q ↦ match q with | 3 => 1 | _ => 0
  have hoffA : offA 0 = 0 ∧ offA 1 = 1 ∧ offA 2 = 1 ∧ offA 3 = 1 := ⟨rfl, rfl, rfl, rfl⟩
  have hoffB : offB 0 = 0 ∧ offB 1 = 0 ∧ offB 2 = 1 ∧ offB 3 = 1 := ⟨rfl, rfl, rfl, rfl⟩
  have hoffC : offC 0 = 0 ∧ offC 1 = 0 ∧ offC 2 = 0 ∧ offC 3 = 1 := ⟨rfl, rfl, rfl, rfl⟩
  have hinv : ∀ c₁ c₂ : Fin 4 × List Letter4, ex3Automaton.Steps c₁ c₂ →
      c₁.2.count .a + offA c₁.1 + c₂.2.count .d = c₂.2.count .a + offA c₂.1 + c₁.2.count .d ∧
      c₁.2.count .b + offB c₁.1 + c₂.2.count .d = c₂.2.count .b + offB c₂.1 + c₁.2.count .d ∧
      c₁.2.count .c + offC c₁.1 + c₂.2.count .d = c₂.2.count .c + offC c₂.1 + c₁.2.count .d := by
    intro c₁ c₂ h
    induction h with
    | refl => exact ⟨rfl, rfl, rfl⟩
    | @tail c₂ c₃ _ hstep ih =>
      rcases FAwntl.step_iff.mp hstep with ⟨u, v, x, -, hδ, hc₂, hc₃⟩
      have hcnt : ∀ y : Letter4, c₂.2.count y = c₃.2.count y + (if x = y then 1 else 0) := by
        intro y
        rw [hc₂, hc₃]
        simp only [List.count_append, List.count_cons]
        by_cases hxy : x = y
        · simp [hxy]; omega
        · simp [hxy]
      have hca := hcnt .a
      have hcb := hcnt .b
      have hcc := hcnt .c
      have hcd := hcnt .d
      rcases c₂ with ⟨q₂, w₂⟩
      rcases c₃ with ⟨q₃, w₃⟩
      dsimp only at ih hδ hca hcb hcc hcd ⊢
      have hcases : (q₂ = 0 ∧ x = .a ∧ q₃ = 1) ∨ (q₂ = 1 ∧ x = .b ∧ q₃ = 2) ∨
          (q₂ = 2 ∧ x = .c ∧ q₃ = 3) ∨ (q₂ = 3 ∧ x = .d ∧ q₃ = 0) := by
        fin_cases q₂ <;> cases x
        all_goals
          first
          | (simp [ex3Automaton] at hδ; done)
          | exact Or.inl ⟨rfl, rfl, hδ⟩
          | exact Or.inr (Or.inl ⟨rfl, rfl, hδ⟩)
          | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hδ⟩))
          | exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hδ⟩))
      rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        (simp only [↓reduceIte, reduceCtorEq, Nat.add_zero] at hca hcb hcc hcd
         omega)
  have h := hinv (0, w) (0, []) hsteps
  dsimp only [List.count_nil] at h
  omega

/-- Example 3 (`main.tex:301`): intersecting `ex3Automaton.language` with `a^* d^* c^* b^*`
yields `{a^n d^n c^n b^n | n ≥ 0}`. -/
theorem ex3Automaton_language_inf_adcbStar :
    ex3Automaton.language ⊓ adcbStarLang = andncnbnLang := by
  ext w
  rw [Language.mem_inf, mem_adcbStarLang_iff, mem_andncnbnLang_iff]
  constructor
  · rintro ⟨hw_ex3, na, nd, nc, nb, rfl⟩
    have hcnt := ex3Automaton_counts_eq hw_ex3
    have ha : (List.replicate na Letter4.a ++ List.replicate nd Letter4.d ++
        List.replicate nc Letter4.c ++ List.replicate nb Letter4.b).count .a = na := by
      simp [List.count_replicate]
    have hb : (List.replicate na Letter4.a ++ List.replicate nd Letter4.d ++
        List.replicate nc Letter4.c ++ List.replicate nb Letter4.b).count .b = nb := by
      simp [List.count_replicate]
    have hc : (List.replicate na Letter4.a ++ List.replicate nd Letter4.d ++
        List.replicate nc Letter4.c ++ List.replicate nb Letter4.b).count .c = nc := by
      simp [List.count_replicate]
    have hd : (List.replicate na Letter4.a ++ List.replicate nd Letter4.d ++
        List.replicate nc Letter4.c ++ List.replicate nb Letter4.b).count .d = nd := by
      simp [List.count_replicate]
    rw [ha, hb, hc, hd] at hcnt
    have hnb : nb = na := by omega
    have hnc : nc = na := by omega
    have hnd : nd = na := by omega
    exact ⟨na, by rw [hnb, hnc, hnd]⟩
  · rintro ⟨n, rfl⟩
    refine ⟨?_, n, n, n, n, rfl⟩
    rw [FAwntl.mem_language_of_unique_initial (q₀ := (0 : Fin 4)) (Set.mem_singleton _)
      (fun _ h ↦ h)]
    induction n with
    | zero =>
      exact FAwntl.acceptsFrom_of_isAcceptingConfig (by simp [ex3Automaton]) (by simp)
    | succ n ih =>
      have hs1 : ex3Automaton.Step
          (0, List.replicate (n + 1) .a ++ List.replicate (n + 1) .d ++
              List.replicate (n + 1) .c ++ List.replicate (n + 1) .b)
          (1, List.replicate n .a ++ List.replicate (n + 1) .d ++
              List.replicate (n + 1) .c ++ List.replicate (n + 1) .b) :=
        FAwntl.step_iff.mpr
          ⟨[], List.replicate n .a ++ List.replicate (n + 1) .d ++
              List.replicate (n + 1) .c ++ List.replicate (n + 1) .b, .a,
            by simp, Set.mem_singleton _, by simp [List.replicate_succ, List.append_assoc], rfl⟩
      have hs2 : ex3Automaton.Step
          (1, List.replicate n .a ++ List.replicate (n + 1) .d ++
              List.replicate (n + 1) .c ++ List.replicate (n + 1) .b)
          (2, List.replicate n .a ++ List.replicate (n + 1) .d ++
              List.replicate (n + 1) .c ++ List.replicate n .b) := by
        refine FAwntl.step_iff.mpr
          ⟨List.replicate n .a ++ List.replicate (n + 1) .d ++ List.replicate (n + 1) .c,
            List.replicate n .b, .b, ?_, Set.mem_singleton _,
            by simp [List.replicate_succ], rfl⟩
        intro x hx
        simp only [List.mem_append, List.mem_replicate] at hx
        rcases hx with ((⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩) <;> simp [ex3Automaton]
      have hs3 : ex3Automaton.Step
          (2, List.replicate n .a ++ List.replicate (n + 1) .d ++
              List.replicate (n + 1) .c ++ List.replicate n .b)
          (3, List.replicate n .a ++ List.replicate (n + 1) .d ++
              List.replicate n .c ++ List.replicate n .b) := by
        refine FAwntl.step_iff.mpr
          ⟨List.replicate n .a ++ List.replicate (n + 1) .d,
            List.replicate n .c ++ List.replicate n .b, .c, ?_, Set.mem_singleton _,
            by simp [List.replicate_succ, List.append_assoc],
            by simp [List.append_assoc]⟩
        intro x hx
        simp only [List.mem_append, List.mem_replicate] at hx
        rcases hx with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [ex3Automaton]
      have hs4 : ex3Automaton.Step
          (3, List.replicate n .a ++ List.replicate (n + 1) .d ++
              List.replicate n .c ++ List.replicate n .b)
          (0, List.replicate n .a ++ List.replicate n .d ++
              List.replicate n .c ++ List.replicate n .b) := by
        refine FAwntl.step_iff.mpr
          ⟨List.replicate n .a,
            List.replicate n .d ++ List.replicate n .c ++ List.replicate n .b, .d, ?_,
            Set.mem_singleton _,
            by simp [List.replicate_succ, List.append_assoc],
            by simp [List.append_assoc]⟩
        intro x hx
        rcases List.mem_replicate.mp hx with ⟨-, rfl⟩
        simp [ex3Automaton]
      exact (((ih.of_step hs4).of_step hs3).of_step hs2).of_step hs1

/-- Example 3 (`main.tex:301-302`): `ex3Automaton` accepts a non-context-free language. -/
theorem ex3Automaton_language_not_isContextFree : ¬ ex3Automaton.language.IsContextFree := by
  intro hcf
  have hinter : (ex3Automaton.language ⊓ adcbStarLang).IsContextFree :=
    isContextFree_inf_regular hcf adcbStarLang_isRegular
  rw [ex3Automaton_language_inf_adcbStar] at hinter
  exact andncnbnLang_not_isContextFree hinter

/-- Proposition 1 (`main.tex:307-309`): the language class accepted by SFAwtl is not closed under
intersection with regular languages. -/
theorem sfawtl_not_closed_under_inter_regular :
    ∃ (L R : Language Letter4),
      IsSFAwtlLanguage L ∧ R.IsRegular ∧ ¬ IsSFAwtlLanguage (L ⊓ R) := by
  refine ⟨ex3Automaton.language, adcbStarLang, ex3Automaton_language_isSFAwtlLanguage,
    adcbStarLang_isRegular, ?_⟩
  rw [ex3Automaton_language_inf_adcbStar]
  intro hsfa
  exact andncnbnLang_not_isNFAwntlLanguage
    (isNFAwntlLanguage_of_isNFAwtlLanguage
      (isNFAwtlLanguage_of_isDFAwtlLanguage
        (isDFAwtlLanguage_of_isSFAwtlLanguage hsfa)))

end Example3

end Papers.arxiv_2309_02759
