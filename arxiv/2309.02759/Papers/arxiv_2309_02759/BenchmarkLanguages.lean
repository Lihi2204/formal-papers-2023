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

public import Papers.arxiv_2309_02759.ContextFreeTools
public import Papers.arxiv_2309_02759.DPDAToCFG
public import Papers.arxiv_2309_02759.Defs
public import Papers.arxiv_2309_02759.RegularSublanguage
import Mathlib.Data.List.Count

/-!
# Finite Alphabets and Benchmark Separating Languages

This module defines the concrete finite alphabets `{0, 1}`, `{a, b}`, `{a, b, c}`, and
`{a, b, c, d}` used across `arXiv:2309.02759`, and establishes the formal-language classification
of the two benchmark languages `{a^n b^n | n ≥ 0}` and `{a^n d^n c^n b^n | n ≥ 0}`.

## Main definitions

* `Papers.arxiv_2309_02759.Bit`, `Letter2`, `Letter3`, `Letter4`: finite alphabets.
* `Papers.arxiv_2309_02759.anbnLang`: `{a^n b^n | n ≥ 0}` (`main.tex:514-515`).
* `Papers.arxiv_2309_02759.andncnbnLang`: `{a^n d^n c^n b^n | n ≥ 0}` (`main.tex:301`,
  `main.tex:305`).

## Main results

* `Papers.arxiv_2309_02759.anbnLang_isDetLinear`, `anbnLang_isTwoDetLin`,
  `anbnLang_isLinearContextFree`, `anbnLang_isDeterministicContextFree`, `anbnLang_isContextFree`,
  `anbnLang_not_isNFAwntlLanguage`.
* `Papers.arxiv_2309_02759.andncnbnLang_not_isNFAwntlLanguage`,
  `andncnbnLang_not_isContextFree`.
-/

public section

namespace Papers.arxiv_2309_02759

open Cslib.Automata

/-! ### Concrete finite alphabets -/

/-- The binary alphabet `{0, 1}` used for the Dyck language (`main.tex:279`). -/
inductive Bit : Type
  /-- Opening bracket `0`. -/
  | zero
  /-- Closing bracket `1`. -/
  | one
  deriving DecidableEq, Repr

instance : Fintype Bit where
  elems := {.zero, .one}
  complete x := by cases x <;> simp

/-- The two-letter alphabet `{a, b}`. -/
inductive Letter2 : Type
  /-- Letter `a`. -/
  | a
  /-- Letter `b`. -/
  | b
  deriving DecidableEq, Repr

instance : Fintype Letter2 where
  elems := {.a, .b}
  complete x := by cases x <;> simp

/-- The three-letter alphabet `{a, b, c}` used in Example 5 (`main.tex:432`). -/
inductive Letter3 : Type
  /-- Letter `a`. -/
  | a
  /-- Letter `b`. -/
  | b
  /-- Letter `c`. -/
  | c
  deriving DecidableEq, Repr

instance : Fintype Letter3 where
  elems := {.a, .b, .c}
  complete x := by cases x <;> simp

/-- The four-letter alphabet `{a, b, c, d}` used in Examples 1, 3, and 6. -/
inductive Letter4 : Type
  /-- Letter `a`. -/
  | a
  /-- Letter `b`. -/
  | b
  /-- Letter `c`. -/
  | c
  /-- Letter `d`. -/
  | d
  deriving DecidableEq, Repr

instance : Fintype Letter4 where
  elems := {.a, .b, .c, .d}
  complete x := by cases x <;> simp

/-! ### Benchmark language `{a^n b^n | n ≥ 0}` -/

section AnBn

/-- The benchmark linear context-free language `{a^n b^n | n ≥ 0}` (`main.tex:514-515`). -/
def anbnLang : Language Letter2 :=
  { w | ∃ n : ℕ, w = List.replicate n .a ++ List.replicate n .b }

/-- Membership characterization of `anbnLang`. -/
theorem mem_anbnLang_iff {w : List Letter2} :
    w ∈ anbnLang ↔ ∃ n : ℕ, w = List.replicate n .a ++ List.replicate n .b :=
  Iff.rfl

/-- `anbnLang` is accepted by a 2-state deterministic 2-head finite automaton (`2detLIN`). -/
theorem anbnLang_isTwoDetLin : IsTwoDetLin anbnLang := by
  let M : TwoHeadDFA Bool Letter2 :=
    { start := false
      accept := {false}
      dir := fun s ↦ if s then .right else .left
      step := fun s x ↦
        match s, x with
        | false, .a => some true
        | true, .b => some false
        | _, _ => none }
  refine isTwoDetLin_iff.mpr ⟨inferInstance, Bool, inferInstance, M, ?_⟩
  ext w
  rw [TwoHeadDFA.mem_language_iff, mem_anbnLang_iff]
  constructor
  · intro hacc
    rcases TwoHeadDFA.acceptsFrom_iff.mp hacc with ⟨qf, hqf, hsteps⟩
    have hqf_eq : qf = false := hqf
    subst hqf_eq
    clear hacc hqf
    induction hn : w.length using Nat.strong_induction_on generalizing w with
    | ind n ih =>
      rcases Relation.ReflTransGen.cases_head hsteps with heq | ⟨⟨q₁, w₁⟩, hs₁, hrest₁⟩
      · injection heq with _ hw
        exact ⟨0, hw⟩
      · rcases TwoHeadDFA.step_iff.mp hs₁ with ⟨hd₁, x₁, hw₁, hst₁⟩ | ⟨hd₁, -, -, -⟩
        · dsimp only at hw₁ hst₁
          have hx₁ : x₁ = .a ∧ q₁ = true := by
            cases x₁ with
            | a => exact ⟨rfl, (Option.some.inj hst₁).symm⟩
            | b => simp [M] at hst₁
          rcases hx₁ with ⟨rfl, rfl⟩
          rcases Relation.ReflTransGen.cases_head hrest₁ with heq | ⟨⟨q₂, w₂⟩, hs₂, hrest₂⟩
          · cases heq
          · rcases TwoHeadDFA.step_iff.mp hs₂ with ⟨hd₂, -, -, -⟩ | ⟨hd₂, x₂, hw₂, hst₂⟩
            · simp [M] at hd₂
            · dsimp only at hw₂ hst₂
              have hx₂ : x₂ = .b ∧ q₂ = false := by
                cases x₂ with
                | a => simp [M] at hst₂
                | b => exact ⟨rfl, (Option.some.inj hst₂).symm⟩
              rcases hx₂ with ⟨rfl, rfl⟩
              obtain ⟨k, hk⟩ := ih w₂.length (by simp [← hn, hw₁, hw₂]; omega) w₂ hrest₂ rfl
              refine ⟨k + 1, ?_⟩
              rw [hw₁, hw₂, hk, List.replicate_succ (n := k) (a := Letter2.a),
                List.replicate_succ' (n := k) (a := Letter2.b)]
              simp [List.append_assoc]
        · simp [M] at hd₁
  · rintro ⟨n, rfl⟩
    refine TwoHeadDFA.acceptsFrom_iff.mpr ⟨false, rfl, ?_⟩
    induction n with
    | zero => exact .refl
    | succ n ih =>
      have h1 : M.Step (false, List.replicate (n + 1) .a ++ List.replicate (n + 1) .b)
          (true, List.replicate n .a ++ List.replicate (n + 1) .b) :=
        TwoHeadDFA.step_iff.mpr (Or.inl ⟨rfl, .a, by simp [List.replicate_succ], rfl⟩)
      have h2 : M.Step (true, List.replicate n .a ++ List.replicate (n + 1) .b)
          (false, List.replicate n .a ++ List.replicate n .b) := by
        refine TwoHeadDFA.step_iff.mpr (Or.inr ⟨rfl, .b, ?_, rfl⟩)
        rw [List.replicate_succ', ← List.append_assoc]
      exact .head h1 (.head h2 ih)

/-- `anbnLang` is linear context-free. -/
theorem anbnLang_isLinearContextFree : IsLinearContextFree anbnLang :=
  isLinearContextFree_of_isTwoDetLin anbnLang_isTwoDetLin

/-- States of the one-turn DPDA accepting `anbnLang`. -/
private inductive AnBnState : Type
  | q0
  | qPush
  | qPop
  | qAcc
  deriving DecidableEq

private instance : Fintype AnBnState where
  elems := {.q0, .qPush, .qPop, .qAcc}
  complete x := by cases x <;> simp

/-- `anbnLang` is accepted by a deterministic one-turn pushdown automaton (`detLIN`). -/
theorem anbnLang_isDetLinear : IsDetLinear anbnLang := by
  let M : DPDA AnBnState Letter2 Bool :=
    { start := .q0
      bottom := false
      accept := {.q0, .qAcc}
      transition := fun q γ opt ↦
        match q, γ, opt with
        | .q0, false, some .a => some ⟨.qPush, [true, false]⟩
        | .qPush, true, some .a => some ⟨.qPush, [true, true]⟩
        | .qPush, true, some .b => some ⟨.qPop, []⟩
        | .qPop, true, some .b => some ⟨.qPop, []⟩
        | .qPop, false, none => some ⟨.qAcc, [false]⟩
        | _, _, _ => none
      epsilon_exclusive := fun q γ x h ↦ by
        cases q <;> cases γ <;> cases x <;> simp at h ⊢ }
  have hstep_cases : ∀ c₁ c₂ : DPDA.Config AnBnState Letter2 Bool, M.Step c₁ c₂ →
      (c₁.state = .q0 ∧ c₂.state = .qPush ∧ c₂.stack.length = c₁.stack.length + 1) ∨
      (c₁.state = .qPush ∧ c₂.state = .qPush ∧ c₂.stack.length = c₁.stack.length + 1) ∨
      (c₁.state = .qPush ∧ c₂.state = .qPop ∧ c₂.stack.length + 1 = c₁.stack.length) ∨
      (c₁.state = .qPop ∧ c₂.state = .qPop ∧ c₂.stack.length + 1 = c₁.stack.length) ∨
      (c₁.state = .qPop ∧ c₂.state = .qAcc ∧ c₂.stack.length = c₁.stack.length) := by
    intro c₁ c₂ h
    rcases c₁ with ⟨q₁, w₁, s₁⟩
    rcases c₂ with ⟨q₂, w₂, s₂⟩
    cases s₁ with
    | nil => simp [DPDA.Step, DPDA.step?] at h
    | cons γ tail =>
      cases q₁ <;> cases γ
      · cases w₁ with
        | nil => simp [DPDA.Step, DPDA.step?, M] at h
        | cons x w₁' =>
          cases x with
          | a =>
            cases Option.some.inj h
            exact Or.inl ⟨rfl, rfl, by simp⟩
          | b => simp [DPDA.Step, DPDA.step?, M] at h
      · cases w₁ with
        | nil => simp [DPDA.Step, DPDA.step?, M] at h
        | cons x w₁' => cases x <;> simp [DPDA.Step, DPDA.step?, M] at h
      · cases w₁ with
        | nil => simp [DPDA.Step, DPDA.step?, M] at h
        | cons x w₁' => cases x <;> simp [DPDA.Step, DPDA.step?, M] at h
      · cases w₁ with
        | nil => simp [DPDA.Step, DPDA.step?, M] at h
        | cons x w₁' =>
          cases x with
          | a =>
            cases Option.some.inj h
            exact Or.inr (Or.inl ⟨rfl, rfl, by simp⟩)
          | b =>
            cases Option.some.inj h
            exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by simp⟩))
      · cases Option.some.inj h
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by simp⟩)))
      · cases w₁ with
        | nil => simp [DPDA.Step, DPDA.step?, M] at h
        | cons x w₁' =>
          cases x with
          | a => simp [DPDA.Step, DPDA.step?, M] at h
          | b =>
            cases Option.some.inj h
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by simp⟩)))
      · cases w₁ <;> simp [DPDA.Step, DPDA.step?, M] at h
      · cases w₁ <;> simp [DPDA.Step, DPDA.step?, M] at h
  have honeTurn : IsOneTurnDPDA M := by
    rw [isOneTurnDPDA_iff]
    intro w c₁ c₂ c₃ _ h12 h23 hdec hinc
    have hpop_stay : ∀ c c', Relation.ReflTransGen M.Step c c' →
        (c.state = .qPop ∨ c.state = .qAcc) →
        (c'.state = .qPop ∨ c'.state = .qAcc) ∧ c'.stack.length ≤ c.stack.length := by
      intro c c' h
      induction h with
      | refl => intro hs; exact ⟨hs, le_refl _⟩
      | tail _ hstep ih =>
        intro hs
        obtain ⟨hb, hlen⟩ := ih hs
        rcases hstep_cases _ _ hstep with
            ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · rcases hb with hb | hb <;> simp [h1] at hb
        · rcases hb with hb | hb <;> simp [h1] at hb
        · rcases hb with hb | hb <;> simp [h1] at hb
        · exact ⟨Or.inl h2, by omega⟩
        · exact ⟨Or.inr h2, by omega⟩
    have hmust_pop : ∀ c c', Relation.ReflTransGen M.Step c c' →
        c'.stack.length < c.stack.length → c'.state = .qPop ∨ c'.state = .qAcc := by
      intro c c' h
      induction h with
      | refl => intro hlt; exact absurd hlt (Nat.lt_irrefl _)
      | @tail b d _ hstep ih =>
        intro hlt
        rcases hstep_cases _ _ hstep with
            ⟨h1, -, hlen⟩ | ⟨h1, -, hlen⟩ | ⟨-, h2, -⟩ | ⟨-, h2, -⟩ | ⟨-, h2, -⟩
        · rcases ih (by omega) with hb | hb <;> simp [h1] at hb
        · rcases ih (by omega) with hb | hb <;> simp [h1] at hb
        · exact Or.inl h2
        · exact Or.inl h2
        · exact Or.inr h2
    have hc₂_pop := hmust_pop c₁ c₂ h12 hdec
    have hc₃_le := (hpop_stay c₂ c₃ h23 hc₂_pop).2
    omega
  refine isDetLinear_iff.mpr ⟨inferInstance, AnBnState, Bool, inferInstance, inferInstance,
    M, honeTurn, ?_⟩
  ext w
  change Acceptor.Accepts M w ↔ w ∈ anbnLang
  rw [DPDA.accepts_iff, mem_anbnLang_iff]
  have hpop_iff : ∀ (k : ℕ) (u : List Letter2),
      (∃ q ∈ M.accept, ∃ stack,
        Relation.ReflTransGen M.Step ⟨.qPop, u, List.replicate k true ++ [false]⟩ ⟨q, [], stack⟩) ↔
      u = List.replicate k .b := by
    intro k
    induction k with
    | zero =>
      intro u
      have hstep : M.Step ⟨.qPop, u, [false]⟩ ⟨.qAcc, u, [false]⟩ :=
        M.step_of_epsilon (q := .qPop) (γ := false) (input := u) (tail := []) rfl
      constructor
      · rintro ⟨q, hq, stack, hrun⟩
        rcases Relation.ReflTransGen.cases_head hrun with heq | ⟨c₁, hs₁, hrest⟩
        · cases heq
          simp [M] at hq
        · cases M.step_deterministic hstep hs₁
          rcases Relation.ReflTransGen.cases_head hrest with heq | ⟨c₂, hs₂, -⟩
          · cases heq
            rfl
          · cases u <;> simp [DPDA.Step, DPDA.step?, M] at hs₂
      · rintro rfl
        exact ⟨.qAcc, Or.inr rfl, [false], .single hstep⟩
    | succ k ih =>
      intro u
      constructor
      · rintro ⟨q, hq, stack, hrun⟩
        rcases Relation.ReflTransGen.cases_head hrun with heq | ⟨c₁, hs₁, hrest⟩
        · cases heq
          simp [M] at hq
        · cases u with
          | nil => simp [DPDA.Step, DPDA.step?, M, List.replicate_succ] at hs₁
          | cons x u' =>
            cases x with
            | a => simp [DPDA.Step, DPDA.step?, M, List.replicate_succ] at hs₁
            | b =>
              have hstep : M.Step ⟨.qPop, .b :: u', List.replicate (k + 1) true ++ [false]⟩
                  ⟨.qPop, u', List.replicate k true ++ [false]⟩ :=
                M.step_of_symbol (q := .qPop) (γ := true) (a := .b) (input := u')
                  (tail := List.replicate k true ++ [false]) rfl
              cases M.step_deterministic hstep hs₁
              have hu' := (ih u').mp ⟨q, hq, stack, hrest⟩
              simp [hu', List.replicate_succ]
      · rintro rfl
        have hstep : M.Step ⟨.qPop, List.replicate (k + 1) .b,
            List.replicate (k + 1) true ++ [false]⟩
            ⟨.qPop, List.replicate k .b, List.replicate k true ++ [false]⟩ :=
          M.step_of_symbol (q := .qPop) (γ := true) (a := .b) (input := List.replicate k .b)
            (tail := List.replicate k true ++ [false]) rfl
        obtain ⟨q, hq, stack, hrest⟩ := (ih (List.replicate k .b)).mpr rfl
        exact ⟨q, hq, stack, .head hstep hrest⟩
  have hpush_iff : ∀ (u : List Letter2) (k : ℕ), 1 ≤ k →
      ((∃ q ∈ M.accept, ∃ stack,
        Relation.ReflTransGen M.Step ⟨.qPush, u, List.replicate k true ++ [false]⟩ ⟨q, [], stack⟩) ↔
      ∃ m : ℕ, u = List.replicate m .a ++ List.replicate (k + m) .b) := by
    intro u
    induction u with
    | nil =>
      intro k hk
      constructor
      · rintro ⟨q, hq, stack, hrun⟩
        rcases Relation.ReflTransGen.cases_head hrun with heq | ⟨c₁, hs₁, -⟩
        · cases heq
          simp [M] at hq
        · cases k with
          | zero => omega
          | succ k' => simp [DPDA.Step, DPDA.step?, M, List.replicate_succ] at hs₁
      · rintro ⟨m, hm⟩
        have hlen := congrArg List.length hm
        simp at hlen
        omega
    | cons x u' ih =>
      intro k hk
      cases k with
      | zero => omega
      | succ k' =>
        cases x with
        | a =>
          have hstep : M.Step ⟨.qPush, .a :: u', List.replicate (k' + 1) true ++ [false]⟩
              ⟨.qPush, u', List.replicate (k' + 2) true ++ [false]⟩ :=
            M.step_of_symbol (q := .qPush) (γ := true) (a := .a) (input := u')
              (tail := List.replicate k' true ++ [false]) rfl
          constructor
          · rintro ⟨q, hq, stack, hrun⟩
            rcases Relation.ReflTransGen.cases_head hrun with heq | ⟨c₁, hs₁, hrest⟩
            · cases heq
            · cases M.step_deterministic hstep hs₁
              obtain ⟨m, rfl⟩ := (ih (k' + 2) (by omega)).mp ⟨q, hq, stack, hrest⟩
              refine ⟨m + 1, ?_⟩
              rw [List.replicate_succ (n := m) (a := Letter2.a), List.cons_append,
                show k' + 2 + m = k' + 1 + (m + 1) by omega]
          · rintro ⟨m, hm⟩
            cases m with
            | zero => simp [List.replicate_succ] at hm
            | succ m' =>
              simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at hm
              have hm' : u' = List.replicate m' .a ++ List.replicate (k' + 2 + m') .b := by
                simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hm
              obtain ⟨q, hq, stack, hrest⟩ := (ih (k' + 2) (by omega)).mpr ⟨m', hm'⟩
              exact ⟨q, hq, stack, .head hstep hrest⟩
        | b =>
          have hstep : M.Step ⟨.qPush, .b :: u', List.replicate (k' + 1) true ++ [false]⟩
              ⟨.qPop, u', List.replicate k' true ++ [false]⟩ :=
            M.step_of_symbol (q := .qPush) (γ := true) (a := .b) (input := u')
              (tail := List.replicate k' true ++ [false]) rfl
          constructor
          · rintro ⟨q, hq, stack, hrun⟩
            rcases Relation.ReflTransGen.cases_head hrun with heq | ⟨c₁, hs₁, hrest⟩
            · cases heq
            · cases M.step_deterministic hstep hs₁
              have hu' := (hpop_iff k' u').mp ⟨q, hq, stack, hrest⟩
              exact ⟨0, by simp [hu', List.replicate_succ]⟩
          · rintro ⟨m, hm⟩
            cases m with
            | zero =>
              simp only [List.replicate_zero, List.nil_append, Nat.add_zero, List.replicate_succ,
                List.cons.injEq, true_and] at hm
              obtain ⟨q, hq, stack, hrest⟩ := (hpop_iff k' u').mpr hm
              exact ⟨q, hq, stack, .head hstep hrest⟩
            | succ m' => simp [List.replicate_succ] at hm
  cases w with
  | nil =>
    constructor
    · intro _; exact ⟨0, rfl⟩
    · intro _; exact ⟨.q0, Or.inl rfl, [false], .refl⟩
  | cons x w' =>
    cases x with
    | b =>
      constructor
      · rintro ⟨q, hq, stack, hrun⟩
        rcases Relation.ReflTransGen.cases_head hrun with heq | ⟨c₁, hs₁, -⟩
        · cases heq
        · simp [DPDA.initial, DPDA.Step, DPDA.step?, M] at hs₁
      · rintro ⟨n, hn⟩
        cases n <;> simp [List.replicate_succ] at hn
    | a =>
      have hstep : M.Step (M.initial (.a :: w')) ⟨.qPush, w', [true, false]⟩ :=
        M.step_of_symbol (q := .q0) (γ := false) (a := .a) (input := w') (tail := []) rfl
      constructor
      · rintro ⟨q, hq, stack, hrun⟩
        rcases Relation.ReflTransGen.cases_head hrun with heq | ⟨c₁, hs₁, hrest⟩
        · cases heq
        · cases M.step_deterministic hstep hs₁
          obtain ⟨m, rfl⟩ := (hpush_iff w' 1 (le_refl 1)).mp ⟨q, hq, stack, hrest⟩
          refine ⟨m + 1, ?_⟩
          simp [List.replicate_succ, Nat.add_comm]
      · rintro ⟨n, hn⟩
        cases n with
        | zero => simp at hn
        | succ n' =>
          rw [List.replicate_succ (n := n') (a := Letter2.a), List.cons_append] at hn
          injection hn with _ hn'
          have hm : w' = List.replicate n' .a ++ List.replicate (1 + n') .b := by
            simpa [Nat.add_comm] using hn'
          obtain ⟨q, hq, stack, hrest⟩ := (hpush_iff w' 1 (le_refl 1)).mpr ⟨n', hm⟩
          exact ⟨q, hq, stack, .head hstep hrest⟩

/-- `anbnLang` is deterministic context-free. -/
theorem anbnLang_isDeterministicContextFree : Cslib.Language.IsDeterministicContextFree anbnLang :=
  isDeterministicContextFree_of_isDetLinear anbnLang_isDetLinear

/-- `anbnLang` is context-free. -/
theorem anbnLang_isContextFree : anbnLang.IsContextFree :=
  isContextFree_of_isLinearContextFree anbnLang_isLinearContextFree

/-- `anbnLang` is not regular. -/
theorem anbnLang_not_isRegular : ¬ anbnLang.IsRegular := by
  rintro ⟨σ, hσ, M, hM⟩
  let p := Fintype.card σ
  let w : List Letter2 := List.replicate p .a ++ List.replicate p .b
  have hw : w ∈ M.accepts := by
    rw [hM]
    exact ⟨p, rfl⟩
  have hlen : Fintype.card σ ≤ w.length := by
    simp [w, p]
  obtain ⟨u, v, z, hw_eq, huv, hv_ne, hpump⟩ := M.pumping_lemma hw hlen
  have hpref : u ++ v = List.replicate (u.length + v.length) .a := by
    have htake := congrArg (List.take (u.length + v.length)) hw_eq
    have hl : (u ++ v ++ z).take (u.length + v.length) = u ++ v := by
      rw [← List.length_append, List.take_left]
    have hr : w.take (u.length + v.length) = List.replicate (u.length + v.length) .a := by
      dsimp only [w]
      rw [List.take_append_of_le_length (by simpa [p] using huv), List.take_replicate,
        min_eq_left huv]
    rw [hl, hr] at htake
    exact htake.symm
  have hv_all_a : ∀ x ∈ v, x = .a := by
    intro x hx
    have hmem : x ∈ u ++ v := List.mem_append_right u hx
    rw [hpref] at hmem
    exact List.eq_of_mem_replicate hmem
  have hv_pos : 0 < v.length := List.length_pos_of_ne_nil hv_ne
  have hv_count_a : v.count .a = v.length :=
    List.count_eq_length.mpr (fun x hx ↦ (hv_all_a x hx).symm)
  have hv_count_b : v.count .b = 0 :=
    List.count_eq_zero.mpr fun hb ↦ by cases hv_all_a .b hb
  have hw2 : u ++ v ++ v ++ z ∈ M.accepts := by
    apply hpump
    refine ⟨u ++ v ++ v, ?_, z, rfl, by simp [List.append_assoc]⟩
    refine ⟨u, rfl, v ++ v, ?_, by simp [List.append_assoc]⟩
    exact Language.mem_kstar.mpr ⟨[v, v], by simp, by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> rfl⟩
  rw [hM] at hw2
  rcases hw2 with ⟨m, hm⟩
  have hca_w : w.count .a = p := by simp [w, List.count_replicate]
  have hcb_w : w.count .b = p := by simp [w, List.count_replicate]
  have hca_eq : (u ++ v ++ z).count .a = p := by rw [← hw_eq, hca_w]
  have hcb_eq : (u ++ v ++ z).count .b = p := by rw [← hw_eq, hcb_w]
  have hca2 : (u ++ v ++ v ++ z).count .a = m := by rw [hm]; simp [List.count_replicate]
  have hcb2 : (u ++ v ++ v ++ z).count .b = m := by rw [hm]; simp [List.count_replicate]
  simp only [List.count_append] at hca_eq hcb_eq hca2 hcb2
  omega

/-- Every word in `anbnLang` is uniquely determined by its letter counts, so any letter-equivalent
sublanguage of `anbnLang` equals `anbnLang`. -/
private lemma eq_of_sub_letterEquiv_anbnLang {R : Language Letter2}
    (hsub : R ≤ anbnLang) (heq : LetterEquiv anbnLang R) : R = anbnLang := by
  ext w
  constructor
  · exact fun hw ↦ hsub hw
  · intro hw
    rcases hw with ⟨n, rfl⟩
    obtain ⟨y, hyR, hperm⟩ := (letterEquiv_iff.mp heq).1 _ ⟨n, rfl⟩
    rcases hsub hyR with ⟨m, rfl⟩
    have hca := hperm.count_eq (a := Letter2.a)
    simp only [List.count_append, List.count_replicate] at hca
    have hne : (Letter2.b == Letter2.a) = false := rfl
    simp only [beq_self_eq_true, ↓reduceIte, hne, Bool.false_eq_true, Nat.add_zero] at hca
    subst hca
    exact hyR

/-- `anbnLang` is not accepted by any NFAwntl (`main.tex:514`). -/
theorem anbnLang_not_isNFAwntlLanguage : ¬ IsNFAwntlLanguage anbnLang := by
  intro h
  obtain ⟨R, hsub, hreg, heq⟩ := exists_regular_sublanguage_letterEquiv h
  rw [eq_of_sub_letterEquiv_anbnLang hsub heq] at hreg
  exact anbnLang_not_isRegular hreg

end AnBn

/-! ### Benchmark language `{a^n d^n c^n b^n | n ≥ 0}` -/

section AnDnCnBn

/-- The benchmark non-context-free language `{a^n d^n c^n b^n | n ≥ 0}`
(`main.tex:301`, `main.tex:305`). -/
def andncnbnLang : Language Letter4 :=
  { w | ∃ n : ℕ,
      w = List.replicate n .a ++ List.replicate n .d ++
          List.replicate n .c ++ List.replicate n .b }

/-- Membership characterization of `andncnbnLang`. -/
theorem mem_andncnbnLang_iff {w : List Letter4} :
    w ∈ andncnbnLang ↔
      ∃ n : ℕ,
        w = List.replicate n .a ++ List.replicate n .d ++
            List.replicate n .c ++ List.replicate n .b :=
  Iff.rfl

private lemma count_andncnbn (n : ℕ) (x : Letter4) :
    (List.replicate n Letter4.a ++ List.replicate n Letter4.d ++
      List.replicate n Letter4.c ++ List.replicate n Letter4.b).count x = n := by
  cases x <;> simp [List.count_replicate]

/-- `andncnbnLang` is not regular. -/
theorem andncnbnLang_not_isRegular : ¬ andncnbnLang.IsRegular := by
  rintro ⟨σ, hσ, M, hM⟩
  let p := Fintype.card σ
  let w : List Letter4 :=
    List.replicate p .a ++ List.replicate p .d ++ List.replicate p .c ++ List.replicate p .b
  have hw : w ∈ M.accepts := by
    rw [hM]
    exact ⟨p, rfl⟩
  have hlen : Fintype.card σ ≤ w.length := by
    simp only [w, List.length_append, List.length_replicate, p]
    omega
  obtain ⟨u, v, z, hw_eq, huv, hv_ne, hpump⟩ := M.pumping_lemma hw hlen
  have hpref : u ++ v = List.replicate (u.length + v.length) .a := by
    have htake := congrArg (List.take (u.length + v.length)) hw_eq
    have hl : (u ++ v ++ z).take (u.length + v.length) = u ++ v := by
      rw [← List.length_append, List.take_left]
    have hr : w.take (u.length + v.length) = List.replicate (u.length + v.length) .a := by
      have hw_assoc : w = List.replicate p .a ++
          (List.replicate p .d ++ List.replicate p .c ++ List.replicate p .b) := by
        simp [w, List.append_assoc]
      rw [hw_assoc, List.take_append_of_le_length (by simpa [p] using huv), List.take_replicate,
        min_eq_left huv]
    rw [hl, hr] at htake
    exact htake.symm
  have hv_all_a : ∀ x ∈ v, x = .a := by
    intro x hx
    have hmem : x ∈ u ++ v := List.mem_append_right u hx
    rw [hpref] at hmem
    exact List.eq_of_mem_replicate hmem
  have hv_pos : 0 < v.length := List.length_pos_of_ne_nil hv_ne
  have hv_count_a : v.count .a = v.length :=
    List.count_eq_length.mpr (fun x hx ↦ (hv_all_a x hx).symm)
  have hv_count_b : v.count .b = 0 :=
    List.count_eq_zero.mpr fun hb ↦ by cases hv_all_a .b hb
  have hw2 : u ++ v ++ v ++ z ∈ M.accepts := by
    apply hpump
    refine ⟨u ++ v ++ v, ?_, z, rfl, by simp [List.append_assoc]⟩
    refine ⟨u, rfl, v ++ v, ?_, by simp [List.append_assoc]⟩
    exact Language.mem_kstar.mpr ⟨[v, v], by simp, by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> rfl⟩
  rw [hM] at hw2
  rcases hw2 with ⟨m, hm⟩
  have hca_eq : (u ++ v ++ z).count .a = p := by rw [← hw_eq]; exact count_andncnbn p .a
  have hcb_eq : (u ++ v ++ z).count .b = p := by rw [← hw_eq]; exact count_andncnbn p .b
  have hca2 : (u ++ v ++ v ++ z).count .a = m := by rw [hm]; exact count_andncnbn m .a
  have hcb2 : (u ++ v ++ v ++ z).count .b = m := by rw [hm]; exact count_andncnbn m .b
  simp only [List.count_append] at hca_eq hcb_eq hca2 hcb2
  omega

/-- Any letter-equivalent sublanguage of `andncnbnLang` equals `andncnbnLang`. -/
private lemma eq_of_sub_letterEquiv_andncnbnLang {R : Language Letter4}
    (hsub : R ≤ andncnbnLang) (heq : LetterEquiv andncnbnLang R) : R = andncnbnLang := by
  ext w
  constructor
  · exact fun hw ↦ hsub hw
  · intro hw
    rcases hw with ⟨n, rfl⟩
    obtain ⟨y, hyR, hperm⟩ := (letterEquiv_iff.mp heq).1 _ ⟨n, rfl⟩
    rcases hsub hyR with ⟨m, rfl⟩
    have hca := hperm.count_eq (a := Letter4.a)
    rw [count_andncnbn n .a, count_andncnbn m .a] at hca
    subst hca
    exact hyR

/-- `andncnbnLang` is not accepted by any NFAwntl (`main.tex:305`, `main.tex:597`). -/
theorem andncnbnLang_not_isNFAwntlLanguage : ¬ IsNFAwntlLanguage andncnbnLang := by
  intro h
  obtain ⟨R, hsub, hreg, heq⟩ := exists_regular_sublanguage_letterEquiv h
  rw [eq_of_sub_letterEquiv_andncnbnLang hsub heq] at hreg
  exact andncnbnLang_not_isRegular hreg

/-- `andncnbnLang` is not context-free (`main.tex:301`). -/
theorem andncnbnLang_not_isContextFree : ¬ andncnbnLang.IsContextFree := by
  intro hcf
  obtain ⟨p, hp1, hpump⟩ := cfg_pumping_lemma hcf
  let w : List Letter4 :=
    List.replicate p .a ++ List.replicate p .d ++ List.replicate p .c ++ List.replicate p .b
  have hw : w ∈ andncnbnLang := ⟨p, rfl⟩
  have hlen : p ≤ w.length := by
    simp only [w, List.length_append, List.length_replicate]
    omega
  obtain ⟨u, v, x, y, z, hw_eq, hvy_ne, hvxy_le, hk⟩ := hpump w hw hlen
  let mid := v ++ x ++ y
  have hw_mid : w = u ++ mid ++ z := by simpa [mid, List.append_assoc] using hw_eq
  have hmid_get : ∀ (k : ℕ) (hk : k < mid.length),
      ∃ hk' : u.length + k < w.length, w[u.length + k]'hk' = mid[k]'hk := by
    intro k hk_lt
    have hk' : u.length + k < w.length := by
      have := congrArg List.length hw_mid
      simp only [List.length_append] at this
      omega
    refine ⟨hk', ?_⟩
    have h1 : (u ++ mid ++ z)[u.length + k]'(by rw [← hw_mid]; exact hk') = mid[k]'hk_lt := by
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
      simp
    simpa [hw_mid] using h1
  have hw_pos_a : ∀ (i : ℕ) (hi : i < w.length), w[i]'hi = .a → i < p := by
    intro i hi hget
    by_contra hge
    push Not at hge
    have hw' : w = List.replicate p Letter4.a ++
        (List.replicate p Letter4.d ++ List.replicate p Letter4.c ++
          List.replicate p Letter4.b) := by
      simp [w, List.append_assoc]
    have hmem : (List.replicate p Letter4.a ++
        (List.replicate p Letter4.d ++ List.replicate p Letter4.c ++
          List.replicate p Letter4.b))[i]'(hw' ▸ hi) ∈
        (List.replicate p Letter4.d ++ List.replicate p Letter4.c ++
          List.replicate p Letter4.b) := by
      rw [List.getElem_append_right (by simp; omega)]
      exact List.getElem_mem _
    have heq' : (List.replicate p Letter4.a ++
        (List.replicate p Letter4.d ++ List.replicate p Letter4.c ++
          List.replicate p Letter4.b))[i]'(hw' ▸ hi) = .a := by
      simpa only [← hw'] using hget
    rw [heq'] at hmem
    simp at hmem
  have hw_pos_c : ∀ (i : ℕ) (hi : i < w.length), w[i]'hi = .c → 2 * p ≤ i := by
    intro i hi hget
    by_contra hlt
    push Not at hlt
    have hw' : w = (List.replicate p Letter4.a ++ List.replicate p Letter4.d) ++
        (List.replicate p Letter4.c ++ List.replicate p Letter4.b) := by
      simp [w, List.append_assoc]
    have hmem : ((List.replicate p Letter4.a ++ List.replicate p Letter4.d) ++
        (List.replicate p Letter4.c ++ List.replicate p Letter4.b))[i]'(hw' ▸ hi) ∈
        (List.replicate p Letter4.a ++ List.replicate p Letter4.d) := by
      rw [List.getElem_append_left (by simp; omega)]
      exact List.getElem_mem _
    have heq' : ((List.replicate p Letter4.a ++ List.replicate p Letter4.d) ++
        (List.replicate p Letter4.c ++ List.replicate p Letter4.b))[i]'(hw' ▸ hi) = .c := by
      simpa only [← hw'] using hget
    rw [heq'] at hmem
    simp at hmem
  have hw_pos_d : ∀ (i : ℕ) (hi : i < w.length), w[i]'hi = .d → i < 2 * p := by
    intro i hi hget
    by_contra hge
    push Not at hge
    have hw' : w = (List.replicate p Letter4.a ++ List.replicate p Letter4.d) ++
        (List.replicate p Letter4.c ++ List.replicate p Letter4.b) := by
      simp [w, List.append_assoc]
    have hmem : ((List.replicate p Letter4.a ++ List.replicate p Letter4.d) ++
        (List.replicate p Letter4.c ++ List.replicate p Letter4.b))[i]'(hw' ▸ hi) ∈
        (List.replicate p Letter4.c ++ List.replicate p Letter4.b) := by
      rw [List.getElem_append_right (by simp; omega)]
      exact List.getElem_mem _
    have heq' : ((List.replicate p Letter4.a ++ List.replicate p Letter4.d) ++
        (List.replicate p Letter4.c ++ List.replicate p Letter4.b))[i]'(hw' ▸ hi) = .d := by
      simpa only [← hw'] using hget
    rw [heq'] at hmem
    simp at hmem
  have hw_pos_b : ∀ (i : ℕ) (hi : i < w.length), w[i]'hi = .b → 3 * p ≤ i := by
    intro i hi hget
    by_contra hlt
    push Not at hlt
    have hmem : w[i]'hi ∈
        (List.replicate p Letter4.a ++ List.replicate p Letter4.d ++
          List.replicate p Letter4.c) := by
      rw [show w[i]'hi =
          (List.replicate p Letter4.a ++ List.replicate p Letter4.d ++
            List.replicate p Letter4.c)[i]'(by simp; omega)
        from List.getElem_append_left (by simp; omega)]
      exact List.getElem_mem _
    rw [hget] at hmem
    simp at hmem
  have hmid_len : mid.length ≤ p := hvxy_le
  have hnot_ac : ¬ (Letter4.a ∈ mid ∧ Letter4.c ∈ mid) := by
    rintro ⟨ha, hc⟩
    obtain ⟨i, hi, hget_i⟩ := List.mem_iff_getElem.mp ha
    obtain ⟨j, hj, hget_j⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨hi', hwi⟩ := hmid_get i hi
    obtain ⟨hj', hwj⟩ := hmid_get j hj
    have h1 := hw_pos_a _ hi' (hwi.trans hget_i)
    have h2 := hw_pos_c _ hj' (hwj.trans hget_j)
    omega
  have hnot_db : ¬ (Letter4.d ∈ mid ∧ Letter4.b ∈ mid) := by
    rintro ⟨hd, hb⟩
    obtain ⟨i, hi, hget_i⟩ := List.mem_iff_getElem.mp hd
    obtain ⟨j, hj, hget_j⟩ := List.mem_iff_getElem.mp hb
    obtain ⟨hi', hwi⟩ := hmid_get i hi
    obtain ⟨hj', hwj⟩ := hmid_get j hj
    have h1 := hw_pos_d _ hi' (hwi.trans hget_i)
    have h2 := hw_pos_b _ hj' (hwj.trans hget_j)
    omega
  have hw2 := hk 2
  rcases hw2 with ⟨m, hm⟩
  have hcount_eq : ∀ sym : Letter4,
      (u ++ (List.replicate 2 v).flatten ++ x ++ (List.replicate 2 y).flatten ++ z).count sym =
        p + (v ++ y).count sym := by
    intro sym
    have hw_cnt : (u ++ v ++ x ++ y ++ z).count sym = p := by
      rw [← hw_eq]
      exact count_andncnbn p sym
    simp only [List.replicate_succ, List.replicate_zero, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.count_append] at hw_cnt ⊢
    omega
  have hm_cnt : ∀ sym : Letter4, p + (v ++ y).count sym = m := by
    intro sym
    rw [← hcount_eq sym, hm]
    exact count_andncnbn m sym
  obtain ⟨sym₁, hsym₁⟩ := List.exists_mem_of_ne_nil (v ++ y) hvy_ne
  have hpos : 0 < (v ++ y).count sym₁ := List.count_pos_iff.mpr hsym₁
  have hsym₁_mid : sym₁ ∈ mid := by
    rcases List.mem_append.mp hsym₁ with hv | hy
    · exact List.mem_append_left y (List.mem_append_left x hv)
    · exact List.mem_append_right (v ++ x) hy
  have hex_missing : ∃ sym₂ : Letter4, sym₂ ∉ mid := by
    cases sym₁ with
    | a => exact ⟨.c, fun hc ↦ hnot_ac ⟨hsym₁_mid, hc⟩⟩
    | c => exact ⟨.a, fun ha ↦ hnot_ac ⟨ha, hsym₁_mid⟩⟩
    | d => exact ⟨.b, fun hb ↦ hnot_db ⟨hsym₁_mid, hb⟩⟩
    | b => exact ⟨.d, fun hd ↦ hnot_db ⟨hd, hsym₁_mid⟩⟩
  obtain ⟨sym₂, hsym₂⟩ := hex_missing
  have hsym₂_vy : sym₂ ∉ v ++ y := by
    intro hmem
    apply hsym₂
    rcases List.mem_append.mp hmem with hv | hy
    · exact List.mem_append_left y (List.mem_append_left x hv)
    · exact List.mem_append_right (v ++ x) hy
  have hzero : (v ++ y).count sym₂ = 0 := List.count_eq_zero.mpr hsym₂_vy
  have h1 := hm_cnt sym₁
  have h2 := hm_cnt sym₂
  omega

end AnDnCnBn

end Papers.arxiv_2309_02759
