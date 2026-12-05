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

public import Papers.arxiv_2309_02759.Defs
import CslibFrontier.Foundations.Computability.ContextFreeGrammar
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn

/-!
# Inclusions `2detLIN ⊆ LinCFL` and `detLIN ⊆ DCFL ⊆ CFL`

This module proves the classical formal-language inclusions needed for the incomparability
results of Theorem 1 (`main.tex:517-520`) in `arXiv:2309.02759`:

## Main results

* `Papers.arxiv_2309_02759.isLinearContextFree_of_isTwoDetLin`: every language accepted by a
  deterministic 2-head finite automaton (`2detLIN`) is linear context-free.
* `Papers.arxiv_2309_02759.isContextFree_of_isDeterministicContextFree`: every deterministic
  context-free language (`Cslib.Language.IsDeterministicContextFree`, recognized by
  `Cslib.Automata.DPDA`) is context-free (`Language.IsContextFree`).
* `Papers.arxiv_2309_02759.isContextFree_of_isDetLinear`: every `detLIN` language is
  context-free.
-/

public section

namespace Papers.arxiv_2309_02759

open Cslib.Automata

/-! ### Inclusion `2detLIN ⊆ LinCFL` -/

section TwoHeadToLinear

/-- Every `2detLIN` language is linear context-free. -/
theorem isLinearContextFree_of_isTwoDetLin {α : Type*} {L : Language α} (h : IsTwoDetLin L) :
    IsLinearContextFree L := by
  classical
  rcases isTwoDetLin_iff.mp h with ⟨hfinα, Q, hfinQ, M, rfl⟩
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype α := Fintype.ofFinite α
  let rules : Finset (ContextFreeRule α Q) :=
    (Finset.univ.filter (fun q : Q ↦ q ∈ M.accept)).image (fun q ↦ ⟨q, []⟩) ∪
    (Finset.univ : Finset Q).biUnion fun q ↦
      (Finset.univ : Finset α).biUnion fun a ↦
        match M.step q a with
        | none => ∅
        | some q' =>
          match M.dir q with
          | .left => {⟨q, [.terminal a, .nonterminal q']⟩}
          | .right => {⟨q, [.nonterminal q', .terminal a]⟩}
  let g : ContextFreeGrammar α := ⟨Q, M.start, rules⟩
  have hmem : ∀ r : ContextFreeRule α Q, r ∈ g.rules ↔
      (∃ q ∈ M.accept, r = ⟨q, []⟩) ∨
      (∃ q a q', M.dir q = .left ∧ M.step q a = some q' ∧
        r = ⟨q, [.terminal a, .nonterminal q']⟩) ∨
      (∃ q a q', M.dir q = .right ∧ M.step q a = some q' ∧
        r = ⟨q, [.nonterminal q', .terminal a]⟩) := by
    intro r
    simp only [g, rules, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_biUnion]
    constructor
    · rintro (⟨q, hq, rfl⟩ | ⟨q, a, hr⟩)
      · exact Or.inl ⟨q, hq, rfl⟩
      · cases hs : M.step q a with
        | none => simp [hs] at hr
        | some q' =>
          rw [hs] at hr
          cases hd : M.dir q with
          | left =>
            rw [hd] at hr
            exact Or.inr (Or.inl ⟨q, a, q', hd, hs, Finset.mem_singleton.mp hr⟩)
          | right =>
            rw [hd] at hr
            exact Or.inr (Or.inr ⟨q, a, q', hd, hs, Finset.mem_singleton.mp hr⟩)
    · rintro (⟨q, hq, rfl⟩ | ⟨q, a, q', hd, hs, rfl⟩ | ⟨q, a, q', hd, hs, rfl⟩)
      · exact Or.inl ⟨q, hq, rfl⟩
      · exact Or.inr ⟨q, a, by simp [hs, hd]⟩
      · exact Or.inr ⟨q, a, by simp [hs, hd]⟩
  refine isLinearContextFree_iff.mpr ⟨g, ?_, ?_⟩
  · rw [isLinearGrammar_iff]
    intro r hr
    rcases (hmem r).mp hr with ⟨-, -, rfl⟩ | ⟨-, -, -, -, -, rfl⟩ | ⟨-, -, -, -, -, rfl⟩ <;> simp
  · ext w
    rw [ContextFreeGrammar.mem_language_iff, TwoHeadDFA.mem_language_iff]
    have hiff : ∀ (q : Q) (u : List α),
        g.Derives [.nonterminal q] (u.map Symbol.terminal) ↔ M.AcceptsFrom q u := by
      intro q u
      constructor
      · intro hder
        induction hn : u.length using Nat.strong_induction_on generalizing q u with
        | ind n ih =>
          rcases ContextFreeGrammar.derives_nonterminal_iff.mp hder with hnil | ⟨r, hr, hin, hrest⟩
          · obtain ⟨a, -, ha⟩ := List.map_eq_singleton_iff.mp hnil
            cases ha
          · rcases (hmem r).mp hr with
                ⟨q₁, hq₁, rfl⟩ | ⟨q₁, a, q', hd, hs, rfl⟩ | ⟨q₁, a, q', hd, hs, rfl⟩
            · simp only at hin
              subst hin
              have hw := (ContextFreeGrammar.derives_map_terminal_iff (w := [])).mp hrest
              have hwnil : u = [] := List.map_eq_nil_iff.mp hw
              subst hwnil
              exact TwoHeadDFA.acceptsFrom_iff.mpr ⟨q₁, hq₁, .refl⟩
            · simp only at hin
              subst hin
              have hsplit : g.Derives
                  ([Symbol.terminal a] ++ [Symbol.nonterminal q']) (u.map Symbol.terminal) := hrest
              obtain ⟨x, y, hx, hy, hxy⟩ := hsplit.append_split
              have hx' : x = [Symbol.terminal a] :=
                (ContextFreeGrammar.derives_map_terminal_iff (w := [a])).mp hx
              subst hx'
              obtain ⟨u₁, v₁, rfl, hu₁, hv₁⟩ := List.map_eq_append_iff.mp hxy
              have hu₁' : u₁ = [a] :=
                List.map_injective_iff.mpr (fun _ _ ↦ Symbol.terminal.inj) hu₁
              subst hu₁'
              have hacc' : M.AcceptsFrom q' v₁ :=
                ih v₁.length (by simp [← hn]) q' v₁ (hv₁ ▸ hy) rfl
              rcases TwoHeadDFA.acceptsFrom_iff.mp hacc' with ⟨qf, hqf, hsteps⟩
              exact TwoHeadDFA.acceptsFrom_iff.mpr
                ⟨qf, hqf, .head (TwoHeadDFA.step_iff.mpr (Or.inl ⟨hd, a, rfl, hs⟩)) hsteps⟩
            · simp only at hin
              subst hin
              have hsplit : g.Derives
                  ([Symbol.nonterminal q'] ++ [Symbol.terminal a]) (u.map Symbol.terminal) := hrest
              obtain ⟨x, y, hx, hy, hxy⟩ := hsplit.append_split
              have hy' : y = [Symbol.terminal a] :=
                (ContextFreeGrammar.derives_map_terminal_iff (w := [a])).mp hy
              subst hy'
              obtain ⟨u₁, v₁, rfl, hu₁, hv₁⟩ := List.map_eq_append_iff.mp hxy
              have hv₁' : v₁ = [a] :=
                List.map_injective_iff.mpr (fun _ _ ↦ Symbol.terminal.inj) hv₁
              subst hv₁'
              have hacc' : M.AcceptsFrom q' u₁ :=
                ih u₁.length (by simp [← hn]) q' u₁ (hu₁ ▸ hx) rfl
              rcases TwoHeadDFA.acceptsFrom_iff.mp hacc' with ⟨qf, hqf, hsteps⟩
              exact TwoHeadDFA.acceptsFrom_iff.mpr
                ⟨qf, hqf, .head (TwoHeadDFA.step_iff.mpr (Or.inr ⟨hd, a, rfl, hs⟩)) hsteps⟩
      · intro hacc
        rcases TwoHeadDFA.acceptsFrom_iff.mp hacc with ⟨qf, hqf, hsteps⟩
        have haux : ∀ c₁ c₂ : Q × List α, Relation.ReflTransGen M.Step c₁ c₂ →
            c₂ = (qf, []) →
            g.Derives [.nonterminal c₁.1] (c₁.2.map Symbol.terminal) := by
          intro c₁ c₂ h
          induction h using Relation.ReflTransGen.head_induction_on with
          | refl =>
            intro heq
            subst heq
            exact ContextFreeGrammar.Produces.single
              ⟨⟨qf, []⟩, (hmem _).mpr (Or.inl ⟨qf, hqf, rfl⟩),
                ContextFreeRule.Rewrites.input_output⟩
          | @head c₁ c₂ hstep _ ih =>
            intro heq
            have ih' := ih heq
            rcases c₁ with ⟨q₁, w₁⟩
            rcases c₂ with ⟨q₂, w₂⟩
            rcases TwoHeadDFA.step_iff.mp hstep with
                ⟨hd, a, hw, hs⟩ | ⟨hd, a, hw, hs⟩
            · simp only at hd hs hw
              subst hw
              have hprod : g.Produces [.nonterminal q₁] [.terminal a, .nonterminal q₂] :=
                ⟨⟨q₁, [.terminal a, .nonterminal q₂]⟩,
                  (hmem _).mpr (Or.inr (Or.inl ⟨q₁, a, q₂, hd, hs, rfl⟩)),
                  ContextFreeRule.Rewrites.input_output⟩
              exact hprod.trans_derives (ih'.append_left [.terminal a])
            · simp only at hd hs hw
              subst hw
              have hprod : g.Produces [.nonterminal q₁] [.nonterminal q₂, .terminal a] :=
                ⟨⟨q₁, [.nonterminal q₂, .terminal a]⟩,
                  (hmem _).mpr (Or.inr (Or.inr ⟨q₁, a, q₂, hd, hs, rfl⟩)),
                  ContextFreeRule.Rewrites.input_output⟩
              simpa [List.map_append] using hprod.trans_derives (ih'.append_right [.terminal a])
        exact haux (q, u) (qf, []) hsteps rfl
    exact hiff M.start w

end TwoHeadToLinear

/-! ### Inclusion `DCFL ⊆ CFL` (Empty-stack triple CFG for `Cslib.Automata.DPDA`) -/

section DPDAToCFG

variable {State Γ : Type} {α : Type*}

private abbrev PdaNT (State Γ : Type) : Type :=
  Option (Option State × Γ × Option State)

/-- One step of the augmented empty-stack machine associated to a `DPDA`: normal `DPDA` steps on
`some q`, plus stack-draining steps into `none` from accepting states. -/
private def DrainStep (M : DPDA State α Γ) :
    (Option State × List α × List Γ) → (Option State × List α × List Γ) → Prop
  | (some p, w, s), (some p', w', s') => M.Step ⟨p, w, s⟩ ⟨p', w', s'⟩
  | (some q, w, _ :: s), (none, w', s') => q ∈ M.accept ∧ w' = w ∧ s' = s
  | (none, w, _ :: s), (none, w', s') => w' = w ∧ s' = s
  | _, _ => False

/-- Exact `n`-step reachability for `DrainStep`. -/
private def DrainStepN (M : DPDA State α Γ) :
    ℕ → (Option State × List α × List Γ) → (Option State × List α × List Γ) → Prop
  | 0, c₁, c₂ => c₁ = c₂
  | n + 1, c₁, c₂ => ∃ c', DrainStep M c₁ c' ∧ DrainStepN M n c' c₂

private lemma drainStepN_iff_reflTransGen (M : DPDA State α Γ)
    {c₁ c₂ : Option State × List α × List Γ} :
    Relation.ReflTransGen (DrainStep M) c₁ c₂ ↔ ∃ n, DrainStepN M n c₁ c₂ := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, rfl⟩
    | head hs _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, _, hs, hn⟩
  · rintro ⟨n, hn⟩
    induction n generalizing c₁ with
    | zero => exact hn ▸ .refl
    | succ n ih =>
      rcases hn with ⟨c', hs, hrest⟩
      exact .head hs (ih hrest)

private lemma dpda_step_append_right (M : DPDA State α Γ)
    {p p' : State} {w₁ w₂ u : List α} {s₁ s₂ tail : List Γ}
    (h : M.Step ⟨p, w₁, s₁⟩ ⟨p', w₂, s₂⟩) :
    M.Step ⟨p, w₁ ++ u, s₁ ++ tail⟩ ⟨p', w₂ ++ u, s₂ ++ tail⟩ := by
  cases s₁ with
  | nil => simp [DPDA.Step, DPDA.step?] at h
  | cons γ s₁' =>
    cases he : M.transition p γ none with
    | some move =>
      simp only [DPDA.Step, DPDA.step?, he, Option.some.injEq, DPDA.Config.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      simpa [List.append_assoc] using M.step_of_epsilon (input := w₁ ++ u) (tail := s₁' ++ tail) he
    | none =>
      cases w₁ with
      | nil => simp [DPDA.Step, DPDA.step?, he] at h
      | cons a w₁' =>
        simp only [DPDA.Step, DPDA.step?, he, Option.map_eq_some_iff] at h
        rcases h with ⟨move, ht, hcfg⟩
        injection hcfg with hp hw hs
        subst hp hw hs
        simpa [List.append_assoc] using
          M.step_of_symbol (input := w₁' ++ u) (tail := s₁' ++ tail) ht

private lemma drainStep_append_right (M : DPDA State α Γ)
    {p q : Option State} {w₁ w₂ u : List α} {s₁ s₂ tail : List Γ}
    (h : DrainStep M (p, w₁, s₁) (q, w₂, s₂)) :
    DrainStep M (p, w₁ ++ u, s₁ ++ tail) (q, w₂ ++ u, s₂ ++ tail) := by
  cases p with
  | none =>
    cases q with
    | some _ => cases s₁ <;> exact False.elim h
    | none =>
      cases s₁ with
      | nil => exact False.elim h
      | cons γ s₁' =>
        rcases h with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩
  | some p =>
    cases q with
    | some p' => exact dpda_step_append_right M h
    | none =>
      cases s₁ with
      | nil => exact False.elim h
      | cons γ s₁' =>
        rcases h with ⟨hq, rfl, rfl⟩
        exact ⟨hq, rfl, rfl⟩

private lemma drainSteps_append_right (M : DPDA State α Γ)
    {p q : Option State} {w₁ w₂ u : List α} {s₁ s₂ tail : List Γ}
    (h : Relation.ReflTransGen (DrainStep M) (p, w₁, s₁) (q, w₂, s₂)) :
    Relation.ReflTransGen (DrainStep M) (p, w₁ ++ u, s₁ ++ tail) (q, w₂ ++ u, s₂ ++ tail) := by
  have haux : ∀ c₁ c₂ : Option State × List α × List Γ,
      Relation.ReflTransGen (DrainStep M) c₁ c₂ →
      Relation.ReflTransGen (DrainStep M)
        (c₁.1, c₁.2.1 ++ u, c₁.2.2 ++ tail) (c₂.1, c₂.2.1 ++ u, c₂.2.2 ++ tail) := by
    intro c₁ c₂ h'
    induction h' with
    | refl => exact .refl
    | tail _ hs ih => exact ih.tail (drainStep_append_right M hs)
  exact haux (p, w₁, s₁) (q, w₂, s₂) h

private lemma drainStep_none_input (M : DPDA State α Γ)
    {w : List α} {s : List Γ} {c : Option State × List α × List Γ}
    (h : DrainStep M (none, w, s) c) : c.1 = none ∧ c.2.1 = w := by
  rcases c with ⟨q, w', s'⟩
  cases q with
  | some _ => cases s <;> exact False.elim h
  | none =>
    cases s with
    | nil => exact False.elim h
    | cons _ _ => exact ⟨rfl, h.1⟩

private lemma drainSteps_none_input (M : DPDA State α Γ)
    {w : List α} {s : List Γ} {c : Option State × List α × List Γ}
    (h : Relation.ReflTransGen (DrainStep M) (none, w, s) c) : c.1 = none ∧ c.2.1 = w := by
  have haux : ∀ c₁ c₂ : Option State × List α × List Γ,
      Relation.ReflTransGen (DrainStep M) c₁ c₂ → c₁.1 = none → c₂.1 = none ∧ c₂.2.1 = c₁.2.1 := by
    intro c₁ c₂ h'
    induction h' with
    | refl => intro h1; exact ⟨h1, rfl⟩
    | @tail b d _ hs ih =>
      intro h1
      obtain ⟨hb1, hb2⟩ := ih h1
      rcases b with ⟨pb, wb, sb⟩
      simp only at hb1 hb2
      subst hb1
      obtain ⟨hd1, hd2⟩ := drainStep_none_input M hs
      exact ⟨hd1, hd2.trans hb2⟩
  exact haux (none, w, s) c h rfl

private lemma drainSteps_to_dpda_accept (M : DPDA State α Γ) {p : State} {w : List α}
    {s : List Γ} {r : Option State}
    (hr : r = none ∨ ∃ qf ∈ M.accept, r = some qf)
    (h : Relation.ReflTransGen (DrainStep M) (some p, w, s) (r, [], [])) :
    ∃ q ∈ M.accept, ∃ stack, Relation.ReflTransGen M.Step ⟨p, w, s⟩ ⟨q, [], stack⟩ := by
  have haux : ∀ c₁ c₂ : Option State × List α × List Γ,
      Relation.ReflTransGen (DrainStep M) c₁ c₂ →
      ∀ p₀ : State, c₁.1 = some p₀ → c₂ = (r, [], []) →
      ∃ q ∈ M.accept, ∃ stack,
        Relation.ReflTransGen M.Step ⟨p₀, c₁.2.1, c₁.2.2⟩ ⟨q, [], stack⟩ := by
    intro c₁ c₂ h'
    induction h' using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro p₀ hp₀ heq
      rcases c₂ with ⟨r', w', s'⟩
      simp only [Prod.mk.injEq] at hp₀ heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      subst hp₀
      rcases hr with hnone | ⟨qf, hqf, hsome⟩
      · cases hnone
      · injection hsome with hq
        subst hq
        exact ⟨p₀, hqf, [], .refl⟩
    | @head c₁ c₂ hs hrest ih =>
      intro p₀ hp₀ heq
      rcases c₁ with ⟨p₁, w₁, s₁⟩
      rcases c₂ with ⟨p₂, w₂, s₂⟩
      simp only at hp₀
      subst hp₀
      cases p₂ with
      | some p₂' =>
        obtain ⟨q, hq, stack, hdpda⟩ := ih p₂' rfl heq
        exact ⟨q, hq, stack, .head hs hdpda⟩
      | none =>
        cases s₁ with
        | nil => exact False.elim hs
        | cons γ s₁' =>
          rcases hs with ⟨hp₀_acc, hw21, hs21⟩
          rw [hw21, hs21] at hrest
          have hnone := drainSteps_none_input M (heq ▸ hrest)
          have hw₁ : w₁ = [] := hnone.2.symm
          subst hw₁
          exact ⟨p₀, hp₀_acc, γ :: s₁', .refl⟩
  exact haux (some p, w, s) (r, [], []) h p rfl rfl

private lemma drainSteps_of_dpda_accept (M : DPDA State α Γ) {p q : State} {w : List α}
    {s stack : List Γ} (hq : q ∈ M.accept)
    (h : Relation.ReflTransGen M.Step ⟨p, w, s⟩ ⟨q, [], stack⟩) :
    ∃ r, (r = none ∨ ∃ qf ∈ M.accept, r = some qf) ∧
      Relation.ReflTransGen (DrainStep M) (some p, w, s) (r, [], []) := by
  have hlift : ∀ c₁ c₂ : DPDA.Config State α Γ, Relation.ReflTransGen M.Step c₁ c₂ →
      Relation.ReflTransGen (DrainStep M)
        (some c₁.state, c₁.input, c₁.stack) (some c₂.state, c₂.input, c₂.stack) := by
    intro c₁ c₂ h'
    induction h' with
    | refl => exact .refl
    | tail _ hs ih => exact ih.tail hs
  have h1 := hlift ⟨p, w, s⟩ ⟨q, [], stack⟩ h
  cases stack with
  | nil => exact ⟨some q, Or.inr ⟨q, hq, rfl⟩, h1⟩
  | cons γ rest =>
    have h2 : DrainStep M (some q, [], γ :: rest) (none, [], rest) := ⟨hq, rfl, rfl⟩
    have hdrain : ∀ st : List Γ,
        Relation.ReflTransGen (DrainStep M) (none, [], st) (none, [], []) := by
      intro st
      induction st with
      | nil => exact .refl
      | cons γ' st' ih =>
        have hstep : DrainStep M (none, [], γ' :: st') (none, [], st') := ⟨rfl, rfl⟩
        exact .head hstep ih
    exact ⟨none, Or.inl rfl, h1.trans (.head h2 (hdrain rest))⟩

/-- Key stack-emptying split lemma by induction on step count `n`. -/
private lemma drainStepN_split_stack (M : DPDA State α Γ) :
    ∀ (n : ℕ) (p r : Option State) (w : List α) (s₁ tail : List Γ),
      DrainStepN M n (p, w, s₁ ++ tail) (r, [], []) →
      ∃ (q : Option State) (w₁ w₂ : List α) (n₁ n₂ : ℕ),
        w = w₁ ++ w₂ ∧ n₁ + n₂ = n ∧
        DrainStepN M n₁ (p, w₁, s₁) (q, [], []) ∧
        DrainStepN M n₂ (q, w₂, tail) (r, [], [])
  | n, p, r, w, [], tail, h =>
    ⟨p, [], w, 0, n, rfl, Nat.zero_add n, rfl, h⟩
  | 0, _, _, _, _ :: _, _, h => by
    simp [DrainStepN] at h
  | n + 1, p, r, w, γ :: s₁', tail, h => by
    rcases h with ⟨⟨p', w', s'⟩, hs, hrest⟩
    cases p with
    | none =>
      cases p' with
      | some _ => exact False.elim hs
      | none =>
        rcases hs with ⟨hw', hs'⟩
        rw [hw', hs'] at hrest
        obtain ⟨q, w₁, w₂, n₁, n₂, rfl, hns, h₁, h₂⟩ :=
          drainStepN_split_stack M n none r w s₁' tail hrest
        exact ⟨q, w₁, w₂, n₁ + 1, n₂, rfl, by omega,
          ⟨(none, w₁, s₁'), ⟨rfl, rfl⟩, h₁⟩, h₂⟩
    | some p =>
      cases p' with
      | none =>
        rcases hs with ⟨hp_acc, hw', hs'⟩
        rw [hw', hs'] at hrest
        obtain ⟨q, w₁, w₂, n₁, n₂, rfl, hns, h₁, h₂⟩ :=
          drainStepN_split_stack M n none r w s₁' tail hrest
        exact ⟨q, w₁, w₂, n₁ + 1, n₂, rfl, by omega,
          ⟨(none, w₁, s₁'), ⟨hp_acc, rfl, rfl⟩, h₁⟩, h₂⟩
      | some p' =>
        change M.Step ⟨p, w, γ :: (s₁' ++ tail)⟩ ⟨p', w', s'⟩ at hs
        cases he : M.transition p γ none with
        | some move =>
          have hs_eq : M.Step ⟨p, w, γ :: (s₁' ++ tail)⟩
              ⟨move.state, w, move.replacement ++ (s₁' ++ tail)⟩ := M.step_of_epsilon he
          have hcfg := M.step_deterministic hs_eq hs
          injection hcfg with hp' hw' hs'
          subst hp' hw' hs'
          have hrest' : DrainStepN M n (some move.state, w, (move.replacement ++ s₁') ++ tail)
              (r, [], []) := by simpa [List.append_assoc] using hrest
          obtain ⟨q, w₁, w₂, n₁, n₂, rfl, hns, h₁, h₂⟩ :=
            drainStepN_split_stack M n (some move.state) r w (move.replacement ++ s₁') tail hrest'
          exact ⟨q, w₁, w₂, n₁ + 1, n₂, rfl, by omega,
            ⟨(some move.state, w₁, move.replacement ++ s₁'), M.step_of_epsilon he, h₁⟩, h₂⟩
        | none =>
          cases w with
          | nil => simp [DPDA.Step, DPDA.step?, he] at hs
          | cons a w_tail =>
            simp only [DPDA.Step, DPDA.step?, he, Option.map_eq_some_iff] at hs
            rcases hs with ⟨move, ht, hcfg⟩
            injection hcfg with hp' hw' hs'
            subst hp' hw' hs'
            have hrest' :
                DrainStepN M n (some move.state, w_tail, (move.replacement ++ s₁') ++ tail)
                  (r, [], []) := by simpa [List.append_assoc] using hrest
            obtain ⟨q, w₁, w₂, n₁, n₂, rfl, hns, h₁, h₂⟩ :=
              drainStepN_split_stack M n (some move.state) r w_tail (move.replacement ++ s₁')
                tail hrest'
            exact ⟨q, a :: w₁, w₂, n₁ + 1, n₂, rfl, by omega,
              ⟨(some move.state, w₁, move.replacement ++ s₁'), M.step_of_symbol ht, h₁⟩, h₂⟩

private lemma drainStepN_split_list (M : DPDA State α Γ) :
    ∀ (s : List Γ) (n : ℕ) (p r : Option State) (w : List α),
      DrainStepN M n (p, w, s) (r, [], []) →
      ∃ (f : Fin (s.length + 1) → Option State) (ws : Fin s.length → List α)
        (ns : Fin s.length → ℕ),
        f 0 = p ∧ f (Fin.last s.length) = r ∧
        w = (List.ofFn ws).flatten ∧
        (∀ i : Fin s.length, ns i ≤ n) ∧
        (∀ i : Fin s.length,
          DrainStepN M (ns i) (f i.castSucc, ws i, [s[i]]) (f i.succ, [], []))
  | [], n, p, r, w, h => by
    have h0 : p = r ∧ w = [] := by
      cases n with
      | zero =>
        simp only [DrainStepN, Prod.mk.injEq] at h
        exact ⟨h.1, h.2.1⟩
      | succ n =>
        rcases h with ⟨⟨q', w', s'⟩, hs, -⟩
        cases p with
        | none => cases q' <;> exact False.elim hs
        | some _ =>
          cases q' with
          | none => exact False.elim hs
          | some _ => simp [DrainStep, DPDA.Step, DPDA.step?] at hs
    exact ⟨fun _ ↦ p, Fin.elim0, Fin.elim0, rfl, h0.1, h0.2, fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i⟩
  | γ :: s', n, p, r, w, h => by
    have h' : DrainStepN M n (p, w, [γ] ++ s') (r, [], []) := h
    obtain ⟨q, w₁, w₂, n₁, n₂, rfl, hns, h₁, h₂⟩ :=
      drainStepN_split_stack M n p r w [γ] s' h'
    obtain ⟨f', ws', ns', hf0, hflast, hw₂, hle', hrun'⟩ :=
      drainStepN_split_list M s' n₂ q r w₂ h₂
    let f : Fin (s'.length + 1 + 1) → Option State := Fin.cons p f'
    let ws : Fin (s'.length + 1) → List α := Fin.cons w₁ ws'
    let ns : Fin (s'.length + 1) → ℕ := Fin.cons n₁ ns'
    refine ⟨f, ws, ns, rfl, ?_, ?_, ?_, ?_⟩
    · change f (Fin.last (s'.length + 1)) = r
      rw [← Fin.succ_last]
      simpa [f] using hflast
    · change w₁ ++ w₂ = (List.ofFn ws).flatten
      rw [List.ofFn_succ, List.flatten_cons]
      have hws0 : ws 0 = w₁ := rfl
      rw [hws0]
      exact congrArg (w₁ ++ ·) (hw₂.trans (congrArg List.flatten
        (congrArg List.ofFn (funext fun i ↦ by simp [ws]))))
    · intro i
      refine Fin.cases ?_ ?_ i
      · change n₁ ≤ n
        omega
      · intro j
        change ns' j ≤ n
        have := hle' j
        omega
    · intro i
      refine Fin.cases ?_ ?_ i
      · change DrainStepN M n₁ (p, w₁, [γ]) (f' 0, [], [])
        rwa [hf0]
      · intro j
        have hf1 : f j.succ.castSucc = f' j.castSucc := by
          rw [Fin.castSucc_succ]; simp [f]
        have hf2 : f j.succ.succ = f' j.succ := by simp [f]
        have hws : ws j.succ = ws' j := by simp [ws]
        have hns' : ns j.succ = ns' j := by simp [ns]
        change DrainStepN M (ns j.succ) (f j.succ.castSucc, ws j.succ, [s'[j]])
          (f j.succ.succ, [], [])
        rw [hf1, hf2, hws, hns']
        exact hrun' j

/-- Backwards-invariant predicate for soundness of the empty-stack triple CFG. -/
private inductive DrainMulti (M : DPDA State α Γ) :
    List α → List (Symbol α (PdaNT State Γ)) → Prop
  | nil : DrainMulti M [] []
  | term (a : α) {w : List α} {u : List (Symbol α (PdaNT State Γ))} :
      DrainMulti M w u → DrainMulti M (a :: w) (.terminal a :: u)
  | nt {p r : Option State} {γ : Γ} {w₁ w₂ : List α}
      {u : List (Symbol α (PdaNT State Γ))} :
      Relation.ReflTransGen (DrainStep M) (p, w₁, [γ]) (r, [], []) →
      DrainMulti M w₂ u →
      DrainMulti M (w₁ ++ w₂) (.nonterminal (some (p, γ, r)) :: u)

private lemma drainMulti_append (M : DPDA State α Γ)
    {w₁ w₂ : List α} {u₁ u₂ : List (Symbol α (PdaNT State Γ))}
    (h₁ : DrainMulti M w₁ u₁) (h₂ : DrainMulti M w₂ u₂) :
    DrainMulti M (w₁ ++ w₂) (u₁ ++ u₂) := by
  induction h₁ with
  | nil => exact h₂
  | term a _ ih => exact .term a ih
  | nt hrun _ ih =>
    rw [List.append_assoc]
    exact .nt hrun ih

private lemma drainMulti_append_split (M : DPDA State α Γ)
    {w : List α} {u₁ u₂ : List (Symbol α (PdaNT State Γ))}
    (h : DrainMulti M w (u₁ ++ u₂)) :
    ∃ w₁ w₂, w = w₁ ++ w₂ ∧ DrainMulti M w₁ u₁ ∧ DrainMulti M w₂ u₂ := by
  induction u₁ generalizing w with
  | nil => exact ⟨[], w, rfl, .nil, h⟩
  | cons s u₁ ih =>
    cases h with
    | term a hrest =>
      obtain ⟨w₁, w₂, rfl, h₁, h₂⟩ := ih hrest
      exact ⟨a :: w₁, w₂, rfl, .term a h₁, h₂⟩
    | nt hrun hrest =>
      obtain ⟨w₁, w₂, rfl, h₁, h₂⟩ := ih hrest
      exact ⟨_ ++ w₁, w₂, by simp [List.append_assoc], .nt hrun h₁, h₂⟩

private lemma drainMulti_map_terminal (M : DPDA State α Γ) (w : List α) :
    DrainMulti M w (w.map Symbol.terminal) := by
  induction w with
  | nil => exact .nil
  | cons a w ih => exact .term a ih

private lemma drainMulti_ofFn_to_run (M : DPDA State α Γ) :
    ∀ (s : List Γ) (f : Fin (s.length + 1) → Option State) (w : List α),
      DrainMulti M w (List.ofFn fun i : Fin s.length ↦
        .nonterminal (some (f i.castSucc, s[i], f i.succ))) →
      Relation.ReflTransGen (DrainStep M) (f 0, w, s) (f (Fin.last s.length), [], [])
  | [], f, w, h => by
    cases h
    exact .refl
  | γ :: s', f, w, h => by
    rw [List.ofFn_succ] at h
    cases h with
    | @nt _ _ _ w₁ w₂ _ hfirst hrest =>
      let f' : Fin (s'.length + 1) → Option State := fun i ↦ f i.succ
      have hrest' : DrainMulti M w₂ (List.ofFn fun i : Fin s'.length ↦
          .nonterminal (some (f' i.castSucc, s'[i], f' i.succ))) := by
        have hlist :
            (List.ofFn fun i : Fin s'.length ↦
              Symbol.nonterminal (T := α)
                (some (f i.succ.castSucc, (γ :: s')[i.succ], f i.succ.succ))) =
            (List.ofFn fun i : Fin s'.length ↦
              Symbol.nonterminal (T := α)
                (some (f' i.castSucc, s'[i], f' i.succ))) := by
          refine congrArg List.ofFn (funext fun i ↦ ?_)
          have hf1 : f i.succ.castSucc = f' i.castSucc := by
            simp [f', Fin.castSucc_succ]
          rw [hf1]
          rfl
        simpa [hlist] using hrest
      have htail := drainMulti_ofFn_to_run M s' f' w₂ hrest'
      have hfirst' : Relation.ReflTransGen (DrainStep M)
          (f 0, w₁ ++ w₂, γ :: s') (f 1, w₂, s') := by
        have h1 := drainSteps_append_right M (u := w₂) (tail := s') hfirst
        simpa using h1
      have htail' : Relation.ReflTransGen (DrainStep M)
          (f 1, w₂, s') (f (Fin.last (s'.length + 1)), [], []) := by
        have h0 : f' 0 = f 1 := rfl
        have hlast : f' (Fin.last s'.length) = f (Fin.last (s'.length + 1)) := by
          simp [f', Fin.succ_last]
        rwa [h0, hlast] at htail
      exact hfirst'.trans htail'

/-- Every deterministic context-free language (`Cslib.Language.IsDeterministicContextFree`) is
context-free (`Language.IsContextFree`). -/
theorem isContextFree_of_isDeterministicContextFree {α : Type*} {L : Language α}
    (h : Cslib.Language.IsDeterministicContextFree L) : L.IsContextFree := by
  classical
  rcases h with ⟨hfinα, State, Γ, hfinS, hfinΓ, M, rfl⟩
  let _ : Fintype State := Fintype.ofFinite State
  let _ : Fintype Γ := Fintype.ofFinite Γ
  let _ : Fintype α := Fintype.ofFinite α
  let transRule (p : State) (γ : Γ) (opt : Option α) (move : DPDA.Move State Γ)
      (f : Fin (move.replacement.length + 1) → Option State) :
      ContextFreeRule α (PdaNT State Γ) :=
    ⟨some (some p, γ, f (Fin.last move.replacement.length)),
      opt.toList.map Symbol.terminal ++
        List.ofFn fun i : Fin move.replacement.length ↦
          .nonterminal (some (f i.castSucc, move.replacement[i], f i.succ))⟩
  let startRules : Finset (ContextFreeRule α (PdaNT State Γ)) :=
    {⟨none, [.nonterminal (some (some M.start, M.bottom, none))]⟩} ∪
    (Finset.univ.filter (fun q : State ↦ q ∈ M.accept)).image
      (fun q ↦ ⟨none, [.nonterminal (some (some M.start, M.bottom, some q))]⟩)
  let drainRules : Finset (ContextFreeRule α (PdaNT State Γ)) :=
    ((Finset.univ.filter (fun q : State ↦ q ∈ M.accept)).biUnion fun q ↦
      (Finset.univ : Finset Γ).image fun γ ↦ ⟨some (some q, γ, none), []⟩) ∪
    (Finset.univ : Finset Γ).image fun γ ↦ ⟨some (none, γ, none), []⟩
  let stepRules : Finset (ContextFreeRule α (PdaNT State Γ)) :=
    (Finset.univ : Finset State).biUnion fun p ↦
      (Finset.univ : Finset Γ).biUnion fun γ ↦
        (Finset.univ : Finset (Option α)).biUnion fun opt ↦
          match M.transition p γ opt with
          | none => ∅
          | some move =>
            (Finset.univ.filter (fun f : Fin (move.replacement.length + 1) → Option State ↦
              f 0 = some move.state)).image (transRule p γ opt move)
  let g : ContextFreeGrammar α := ⟨PdaNT State Γ, none, startRules ∪ (drainRules ∪ stepRules)⟩
  have hmem_rules : ∀ r : ContextFreeRule α (PdaNT State Γ), r ∈ g.rules ↔
      (r = ⟨none, [.nonterminal (some (some M.start, M.bottom, none))]⟩) ∨
      (∃ q ∈ M.accept, r = ⟨none, [.nonterminal (some (some M.start, M.bottom, some q))]⟩) ∨
      (∃ q ∈ M.accept, ∃ γ : Γ, r = ⟨some (some q, γ, none), []⟩) ∨
      (∃ γ : Γ, r = ⟨some (none, γ, none), []⟩) ∨
      (∃ (p : State) (γ : Γ) (opt : Option α) (move : DPDA.Move State Γ)
          (f : Fin (move.replacement.length + 1) → Option State),
        M.transition p γ opt = some move ∧ f 0 = some move.state ∧
        r = transRule p γ opt move f) := by
    intro r
    simp only [g, startRules, drainRules, stepRules, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · rintro ((rfl | ⟨q, hq, rfl⟩) | ((⟨q, hq, γ, rfl⟩ | ⟨γ, rfl⟩) | ⟨p, γ, opt, hr⟩))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨q, hq, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨q, hq, γ, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨γ, rfl⟩)))
      · cases ht : M.transition p γ opt with
        | none => simp [ht] at hr
        | some move =>
          rw [ht] at hr
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          rcases hr with ⟨f, hf0, rfl⟩
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨p, γ, opt, move, f, ht, hf0, rfl⟩)))
    · rintro (rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, γ, rfl⟩ | ⟨γ, rfl⟩ | ⟨p, γ, opt, move, f, ht, hf0, rfl⟩)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr ⟨q, hq, rfl⟩)
      · exact Or.inr (Or.inl (Or.inl ⟨q, hq, γ, rfl⟩))
      · exact Or.inr (Or.inl (Or.inr ⟨γ, rfl⟩))
      · refine Or.inr (Or.inr ⟨p, γ, opt, ?_⟩)
        rw [ht]
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨f, hf0, rfl⟩
  have hsound_step : ∀ {u v : List (Symbol α (PdaNT State Γ))} {w : List α},
      g.Produces u v → DrainMulti M w v → Symbol.nonterminal none ∉ u → DrainMulti M w u := by
    intro u v w hprod hmv hnone
    rcases hprod with ⟨r, hr, hrw⟩
    obtain ⟨pre, post, rfl, rfl⟩ := hrw.exists_parts
    obtain ⟨w₁, w_mid_post, rfl, hpre, hmp⟩ := drainMulti_append_split M (u₁ := pre)
      (by simpa [List.append_assoc] using hmv)
    obtain ⟨w_mid, w₂, rfl, hmid, hpost⟩ := drainMulti_append_split M hmp
    have hr_not_none : r.input ≠ none := fun h ↦ hnone (by simp [h])
    rcases (hmem_rules r).mp hr with
        h_eq | ⟨_, _, h_eq⟩ | ⟨q, hq, γ, h_eq⟩ | ⟨γ, h_eq⟩ | ⟨p, γ, opt, move, f, ht, hf0, h_eq⟩
    · exact absurd (by simp [h_eq]) hr_not_none
    · exact absurd (by simp [h_eq]) hr_not_none
    · subst h_eq
      cases hmid
      have hstep : Relation.ReflTransGen (DrainStep M) (some q, [], [γ]) (none, [], []) :=
        .single ⟨hq, rfl, rfl⟩
      simpa [List.append_assoc] using drainMulti_append M hpre (.nt hstep hpost)
    · subst h_eq
      cases hmid
      have hstep : Relation.ReflTransGen (DrainStep M) (none, [], [γ]) (none, [], []) :=
        .single ⟨rfl, rfl⟩
      simpa [List.append_assoc] using drainMulti_append M hpre (.nt hstep hpost)
    · subst h_eq
      obtain ⟨w_opt, w_rest, rfl, hopt, hfn⟩ := drainMulti_append_split M hmid
      have hrun_tail : Relation.ReflTransGen (DrainStep M)
          (some move.state, w_rest, move.replacement)
          (f (Fin.last move.replacement.length), [], []) := by
        have hrun := drainMulti_ofFn_to_run M move.replacement f w_rest hfn
        rwa [hf0] at hrun
      have hfirst : DrainStep M (some p, w_opt ++ w_rest, [γ])
          (some move.state, w_rest, move.replacement) := by
        cases opt with
        | none =>
          cases hopt
          simpa [DrainStep] using M.step_of_epsilon (input := w_rest) (tail := []) ht
        | some a =>
          cases hopt with
          | term _ hnil =>
            cases hnil
            simpa [DrainStep] using M.step_of_symbol (input := w_rest) (tail := []) ht
      have hfull : Relation.ReflTransGen (DrainStep M)
          (some p, w_opt ++ w_rest, [γ])
          (f (Fin.last move.replacement.length), [], []) :=
        .head hfirst hrun_tail
      simpa [transRule, List.append_assoc] using
        drainMulti_append M hpre (.nt hfull hpost)
  have hsound : ∀ {u : List (Symbol α (PdaNT State Γ))} {w : List α},
      g.Derives u (w.map Symbol.terminal) → Symbol.nonterminal none ∉ u → DrainMulti M w u := by
    intro u w hder
    induction hder using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro _
      exact drainMulti_map_terminal M w
    | @head u v hprod _ ih =>
      intro hnone
      have hnone_v : Symbol.nonterminal none ∉ v := by
        rcases hprod with ⟨r, hr, hrw⟩
        obtain ⟨pre, post, rfl, rfl⟩ := hrw.exists_parts
        intro hmem
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hnone hmem
        have hr_ne : r.input ≠ none := fun heq ↦ hnone (Or.inl (Or.inr (congrArg _ heq.symm)))
        rcases hmem with (h1 | h2) | h3
        · exact hnone (Or.inl (Or.inl h1))
        · rcases (hmem_rules r).mp hr with
              h_eq | ⟨_, _, h_eq⟩ | ⟨_, _, _, h_eq⟩ | ⟨_, h_eq⟩ | ⟨_, _, opt, _, _, _, _, h_eq⟩
          · exact hr_ne (by simp [h_eq])
          · exact hr_ne (by simp [h_eq])
          · subst h_eq; simp at h2
          · subst h_eq; simp at h2
          · subst h_eq
            simp only [transRule, List.mem_append, List.mem_map, List.mem_ofFn] at h2
            rcases h2 with ⟨a, -, ha⟩ | ⟨i, hi⟩
            · cases ha
            · cases hi
        · exact hnone (Or.inr h3)
      exact hsound_step hprod (ih hnone_v) hnone
  have hcomplete : ∀ (n : ℕ) (p r : Option State) (γ : Γ) (w : List α),
      DrainStepN M n (p, w, [γ]) (r, [], []) →
      g.Derives [.nonterminal (some (p, γ, r))] (w.map Symbol.terminal) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro p r γ w hrun
      cases n with
      | zero => simp [DrainStepN] at hrun
      | succ n' =>
        rcases hrun with ⟨⟨p', w', s'⟩, hs, hrest⟩
        cases p with
        | none =>
          cases p' with
          | some _ => exact False.elim hs
          | none =>
            rcases hs with ⟨hw', hs'⟩
            rw [hw'] at hrest
            have h0 : r = none ∧ w = [] := by
              have hrt := (drainStepN_iff_reflTransGen M).mpr ⟨n', hrest⟩
              have hni := drainSteps_none_input M hrt
              exact ⟨hni.1, hni.2.symm⟩
            rcases h0 with ⟨rfl, rfl⟩
            exact ContextFreeGrammar.Produces.single
              ⟨⟨some (none, γ, none), []⟩,
                (hmem_rules _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨γ, rfl⟩)))),
                ContextFreeRule.Rewrites.input_output⟩
        | some p =>
          cases p' with
          | none =>
            rcases hs with ⟨hp_acc, hw', hs'⟩
            rw [hw'] at hrest
            have h0 : r = none ∧ w = [] := by
              have hrt := (drainStepN_iff_reflTransGen M).mpr ⟨n', hrest⟩
              have hni := drainSteps_none_input M hrt
              exact ⟨hni.1, hni.2.symm⟩
            rcases h0 with ⟨rfl, rfl⟩
            exact ContextFreeGrammar.Produces.single
              ⟨⟨some (some p, γ, none), []⟩,
                (hmem_rules _).mpr (Or.inr (Or.inr (Or.inl ⟨p, hp_acc, γ, rfl⟩))),
                ContextFreeRule.Rewrites.input_output⟩
          | some p' =>
            change M.Step ⟨p, w, [γ]⟩ ⟨p', w', s'⟩ at hs
            have hstep_case : ∃ (opt : Option α) (move : DPDA.Move State Γ),
                M.transition p γ opt = some move ∧
                p' = move.state ∧ w = opt.toList ++ w' ∧ s' = move.replacement := by
              cases he : M.transition p γ none with
              | some move =>
                have hs_eq := M.step_of_epsilon (input := w) (tail := []) he
                have hcfg := M.step_deterministic hs_eq hs
                injection hcfg with hp' hw' hs'
                subst hp' hw' hs'
                exact ⟨none, move, he, rfl, rfl, by simp⟩
              | none =>
                cases w with
                | nil => simp [DPDA.Step, DPDA.step?, he] at hs
                | cons a wt =>
                  simp only [DPDA.Step, DPDA.step?, he, Option.map_eq_some_iff] at hs
                  rcases hs with ⟨move, ht, hcfg⟩
                  injection hcfg with hp' hw' hs'
                  subst hp' hw' hs'
                  exact ⟨some a, move, ht, rfl, rfl, by simp⟩
            rcases hstep_case with ⟨opt, move, ht, rfl, rfl, rfl⟩
            obtain ⟨f, ws, ns, hf0, hflast, hw', hle, hsub⟩ :=
              drainStepN_split_list M move.replacement n' (some move.state) r w' hrest
            have hprod : g.Produces [.nonterminal (some (some p, γ, r))]
                (opt.toList.map Symbol.terminal ++
                  List.ofFn fun i : Fin move.replacement.length ↦
                    .nonterminal (some (f i.castSucc, move.replacement[i], f i.succ))) := by
              have hrule_mem := (hmem_rules (transRule p γ opt move f)).mpr
                (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, γ, opt, move, f, ht, hf0, rfl⟩))))
              have hrw : (transRule p γ opt move f).Rewrites
                  [.nonterminal (transRule p γ opt move f).input]
                  (transRule p γ opt move f).output :=
                ContextFreeRule.Rewrites.input_output
              have hin : (transRule p γ opt move f).input = some (some p, γ, r) := by
                simp [transRule, hflast]
              rw [hin] at hrw
              exact ⟨transRule p γ opt move f, hrule_mem, hrw⟩
            have hder_list : ∀ (l : List Γ)
                (f' : Fin (l.length + 1) → Option State)
                (ws' : Fin l.length → List α)
                (_ : ∀ i : Fin l.length,
                  g.Derives [.nonterminal (some (f' i.castSucc, l[i], f' i.succ))]
                    ((ws' i).map Symbol.terminal)),
                g.Derives
                  (List.ofFn fun i : Fin l.length ↦
                    .nonterminal (some (f' i.castSucc, l[i], f' i.succ)))
                  (((List.ofFn ws').flatten).map Symbol.terminal) := by
              intro l
              induction l with
              | nil =>
                intro _ _ _
                exact .refl _
              | cons β l' ihl =>
                intro f' ws' hsub'
                rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.map_append]
                simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one]
                have h0 :
                    g.Derives [Symbol.nonterminal (some (f' 0, (β :: l')[0], f' 1))]
                      ((ws' 0).map Symbol.terminal) := by
                  simpa using hsub' 0
                have htail :
                    g.Derives
                      (List.ofFn fun i : Fin l'.length ↦
                        Symbol.nonterminal (some (f' i.succ.castSucc, (β :: l')[i.succ],
                          f' i.succ.succ)))
                      ((List.ofFn fun i ↦ ws' i.succ).flatten.map Symbol.terminal) := by
                  have h := ihl (fun i ↦ f' i.succ) (fun i ↦ ws' i.succ) (fun i ↦ by
                    have hi := hsub' i.succ
                    have hf1 : f' i.succ.castSucc = f' i.castSucc.succ := by
                      rw [Fin.castSucc_succ]
                    simpa [hf1] using hi)
                  have heq :
                      (List.ofFn fun i : Fin l'.length ↦
                        (Symbol.nonterminal (some (f' i.castSucc.succ, l'[i], f' i.succ.succ)) :
                          Symbol α (PdaNT State Γ))) =
                      (List.ofFn fun i : Fin l'.length ↦
                        .nonterminal (some (f' i.succ.castSucc, (β :: l')[i.succ],
                          f' i.succ.succ))) := by
                    refine congrArg List.ofFn (funext fun i ↦ ?_)
                    rw [Fin.castSucc_succ]
                    rfl
                  rwa [← heq]
                rw [← List.singleton_append]
                exact ContextFreeGrammar.Derives.append h0 htail
            have hder_sub : g.Derives
                (List.ofFn fun i : Fin move.replacement.length ↦
                  .nonterminal (some (f i.castSucc, move.replacement[i], f i.succ)))
                (w'.map Symbol.terminal) := by
              rw [hw']
              exact hder_list move.replacement f ws fun i ↦
                ih (ns i) (Nat.lt_succ_of_le (hle i)) _ _ _ _ (hsub i)
            rw [List.map_append]
            exact hprod.trans_derives (hder_sub.append_left _)
  refine ⟨g, ?_⟩
  ext w
  rw [ContextFreeGrammar.mem_language_iff]
  change g.Derives [.nonterminal none] (w.map Symbol.terminal) ↔ Acceptor.Accepts M w
  rw [DPDA.accepts_iff]
  constructor
  · intro hder
    rcases ContextFreeGrammar.derives_nonterminal_iff.mp hder with hnil | ⟨r, hr, hin, hrest⟩
    · obtain ⟨a, -, ha⟩ := List.map_eq_singleton_iff.mp hnil
      cases ha
    · rcases (hmem_rules r).mp hr with
          h_eq | ⟨qf, hqf, h_eq⟩ | ⟨_, _, _, h_eq⟩ | ⟨_, h_eq⟩ | ⟨_, _, _, _, _, _, _, h_eq⟩
      · subst h_eq
        have hdm := hsound hrest (by simp)
        cases hdm with
        | nt hrun hnil =>
          cases hnil
          simpa [DPDA.initial] using drainSteps_to_dpda_accept M (Or.inl rfl) hrun
      · subst h_eq
        have hdm := hsound hrest (by simp)
        cases hdm with
        | nt hrun hnil =>
          cases hnil
          simpa [DPDA.initial] using drainSteps_to_dpda_accept M (Or.inr ⟨qf, hqf, rfl⟩) hrun
      · subst h_eq; cases hin
      · subst h_eq; cases hin
      · subst h_eq; simp [transRule] at hin
  · rintro ⟨q, hq, stack, hdpda⟩
    obtain ⟨r, hr, hdrain⟩ := drainSteps_of_dpda_accept M hq hdpda
    obtain ⟨n, hn⟩ := (drainStepN_iff_reflTransGen M).mp hdrain
    have hder_triple := hcomplete n (some M.start) r M.bottom w hn
    rcases hr with rfl | ⟨qf, hqf, rfl⟩
    · have hstart : g.Produces [.nonterminal none]
          [.nonterminal (some (some M.start, M.bottom, none))] :=
        ⟨⟨none, [.nonterminal (some (some M.start, M.bottom, none))]⟩,
          (hmem_rules _).mpr (Or.inl rfl), ContextFreeRule.Rewrites.input_output⟩
      exact hstart.trans_derives hder_triple
    · have hstart : g.Produces [.nonterminal none]
          [.nonterminal (some (some M.start, M.bottom, some qf))] :=
        ⟨⟨none, [.nonterminal (some (some M.start, M.bottom, some qf))]⟩,
          (hmem_rules _).mpr (Or.inr (Or.inl ⟨qf, hqf, rfl⟩)),
          ContextFreeRule.Rewrites.input_output⟩
      exact hstart.trans_derives hder_triple

/-- Every `detLIN` language is context-free. -/
theorem isContextFree_of_isDetLinear {α : Type*} {L : Language α} (h : IsDetLinear L) :
    L.IsContextFree :=
  isContextFree_of_isDeterministicContextFree (isDeterministicContextFree_of_isDetLinear h)

end DPDAToCFG

end Papers.arxiv_2309_02759
