module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szilárd Zsolt Fazekas, Shinnosuke Seki,
   "Freezing 1-Tag Systems with States", arXiv:2309.02753, https://arxiv.org/abs/2309.02753,
   DOI: https://doi.org/10.4204/EPTCS.386.8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02753.Defs
public import Cslib.Computability.Languages.RegularLanguage
public import Mathlib.Computability.DFA
import Mathlib.Data.Fintype.Option
import Mathlib.Order.WithBot

/-!
# Regular Languages Are Accepted by Fr1TASS

This module formalizes the inclusion of regular languages in Fr1TASS languages
(Section 3, `main.tex:387-396`) of Fazekas and Seki (`arXiv:2309.02753`), reusing
`Cslib.Language.IsRegular`, `Cslib.Automata.DA.FinAcc`, and Mathlib's `DFA`.

## Main definitions

* `Fr1TASS.ofDAFinAcc`: Direct AS-mode Fr1TASS simulation of any deterministic finite automaton
  `Cslib.Automata.DA.FinAcc` (`main.tex:395`).

## Main results

* `Fr1TASS.ofDAFinAcc_langAS`: Exact language equality `L(ofDAFinAcc dfa)_{AS} = language dfa`.
* `lemma_regular_subset_fr1tass`: Every `Cslib.Language.IsRegular` language over a finite
  alphabet is accepted by a finite AS-mode Fr1TASS (`main.tex:391-396`).
* `lemma_dfa_subset_fr1tass`: Corresponding statement for Mathlib `DFA.accepts`.

## References

* S. Z. Fazekas, S. Seki, *Freezing 1-Tag Systems with States*, AFL 2023 / EPTCS 386 (2023),
  arXiv:2309.02753, DOI:10.4204/EPTCS.386.8.
-/

public section

namespace Papers.arxiv_2309_02753

open Cslib.Automata

namespace Fr1TASS

/-- AS-mode Fr1TASS simulating a deterministic automaton `dfa : DA.FinAcc Q α`
(`main.tex:395`): each input letter is overwritten by `⊥` while following `dfa.tr`, and on
seeing `⊥` from an accepting state of `dfa` the system transitions to the unique accepting
state `none : Option Q`. -/
noncomputable def ofDAFinAcc {α Q : Type*} (ordα : LinearOrder α) (dfa : DA.FinAcc Q α) :
    Fr1TASS α (WithBot α) (Option Q) where
  ord :=
    let : LinearOrder α := ordα
    inferInstance
  embed := ⟨WithBot.some, WithBot.coe_injective⟩
  start := some dfa.start
  accept := {none}
  delta s x :=
    match s, x with
    | some q, (a : α) => some (some (dfa.tr q a), some ⊥)
    | some q, ⊥ => by
      classical
      exact if q ∈ dfa.accept then some (none, none) else none
    | none, _ => none
  freezing := by
    let : LinearOrder α := ordα
    intro s x s' y h
    cases s with
    | none => simp at h
    | some q =>
      cases x with
      | bot =>
        classical
        by_cases hc : q ∈ dfa.accept <;> simp [hc] at h
      | coe a =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩
        exact bot_le
  acceptEmpty := by
    classical
    exact decide (dfa.start ∈ dfa.accept)

private theorem ofDAFinAcc_run_prefix {α Q : Type*} (ordα : LinearOrder α)
    (dfa : DA.FinAcc Q α) (q : Q) (u : List α) (k : ℕ) :
    (ofDAFinAcc ordα dfa).run u.length ⟨some q, u.map WithBot.some ++ List.replicate k ⊥⟩ =
      some ⟨some (dfa.mtr q u), List.replicate (k + u.length) ⊥⟩ ∧
    ∀ j ≤ u.length, ∀ c,
      (ofDAFinAcc ordα dfa).run j ⟨some q, u.map WithBot.some ++ List.replicate k ⊥⟩ = some c →
        c.state ≠ none := by
  induction u generalizing q k with
  | nil =>
    refine ⟨by simp [Cslib.FLTS.mtr], ?_⟩
    intro j hj c hc
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst hj0
    simp only [run_zero, Option.some.injEq] at hc
    subst hc
    simp
  | cons a rest ih =>
    have hstep : (ofDAFinAcc ordα dfa).step?
        ⟨some q, (a : WithBot α) :: (rest.map WithBot.some ++ List.replicate k ⊥)⟩ =
        some ⟨some (dfa.tr q a), rest.map WithBot.some ++ List.replicate (k + 1) ⊥⟩ := by
      have happ : (rest.map WithBot.some ++ List.replicate k ⊥) ++ [⊥] =
          rest.map WithBot.some ++ List.replicate (k + 1) ⊥ := by
        rw [List.append_assoc, List.replicate_succ']
      rw [← happ]
      exact step?_cons_write (q' := some (dfa.tr q a)) (b := ⊥) rfl
    obtain ⟨hrun, hne⟩ := ih (dfa.tr q a) (k + 1)
    have hmtr : dfa.mtr q (a :: rest) = dfa.mtr (dfa.tr q a) rest := rfl
    have hlen : k + 1 + rest.length = k + (rest.length + 1) := by omega
    constructor
    · rw [List.length_cons, run_succ, List.map_cons, List.cons_append, hstep, Option.bind_some,
        hmtr, ← hlen]
      exact hrun
    · intro j hj c hc
      cases j with
      | zero =>
        simp only [run_zero, Option.some.injEq] at hc
        subst hc
        simp
      | succ j' =>
        rw [run_succ, List.map_cons, List.cons_append, hstep, Option.bind_some] at hc
        exact hne j' (Nat.le_of_succ_le_succ hj) c hc

theorem ofDAFinAcc_langAS {α Q : Type*} (ordα : LinearOrder α) (dfa : DA.FinAcc Q α) :
    (ofDAFinAcc ordα dfa).langAS = Acceptor.language dfa := by
  refine Language.ext fun w => ?_
  rw [mem_langAS, Acceptor.mem_language]
  change (ofDAFinAcc ordα dfa).AcceptsAS w ↔ dfa.mtr dfa.start w ∈ dfa.accept
  cases w with
  | nil =>
    rw [acceptsAS_nil_iff]
    simp only [ofDAFinAcc, Set.mem_singleton_iff, reduceCtorEq, or_false, decide_eq_true_eq]
    rfl
  | cons a rest =>
    rw [acceptsAS_of_ne_nil (List.cons_ne_nil a rest)]
    have hinit : (ofDAFinAcc ordα dfa).initial (a :: rest) =
        ⟨some dfa.start, (a :: rest).map WithBot.some ++ List.replicate 0 ⊥⟩ := by
      simp [initial_eq, ofDAFinAcc]
    obtain ⟨hrun, hne⟩ := ofDAFinAcc_run_prefix ordα dfa dfa.start (a :: rest) 0
    rw [← hinit] at hrun hne
    constructor
    · rintro ⟨qf, hqf, v, hsteps⟩
      have hqf_eq : qf = none := Set.mem_singleton_iff.mp hqf
      subst hqf_eq
      obtain ⟨n, hn⟩ := exists_run_of_steps hsteps
      by_cases hle : n ≤ (a :: rest).length
      · exact absurd rfl (hne n hle ⟨none, v⟩ hn)
      · have hgt : (a :: rest).length + 1 ≤ n := by omega
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hgt
        rw [run_add, run_succ', hrun, Option.bind_some] at hn
        have hstep_pos : (0 + (a :: rest).length) = rest.length + 1 := by simp
        rw [hstep_pos, List.replicate_succ] at hn
        by_cases hacc : dfa.mtr dfa.start (a :: rest) ∈ dfa.accept
        · exact hacc
        · simp [step?_cons, ofDAFinAcc, hacc] at hn
    · intro hacc
      refine ⟨none, Set.mem_singleton _, List.replicate rest.length ⊥, ?_⟩
      have hstep : (ofDAFinAcc ordα dfa).Step
          ⟨some (dfa.mtr dfa.start (a :: rest)), List.replicate (0 + (a :: rest).length) ⊥⟩
          ⟨none, List.replicate rest.length ⊥⟩ := by
        have hlen : 0 + (a :: rest).length = rest.length + 1 := by simp
        rw [hlen, List.replicate_succ]
        apply step_of_erase
        simp [ofDAFinAcc, hacc]
      exact (steps_of_run hrun).tail hstep

end Fr1TASS

/-- Every finite type admits a linear order (via an arbitrary bijection with `Fin n`). -/
private theorem nonempty_linearOrder_of_finite (α : Type*) [Finite α] :
    Nonempty (LinearOrder α) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  exact ⟨LinearOrder.lift' (Fintype.equivFin α) (Fintype.equivFin α).injective⟩

/-- **Lemma (`main.tex:391-396`)**: For every regular language `R` (`Language.IsRegular`)
over a finite alphabet, there exists a finite AS-mode Fr1TASS accepting `R`. -/
theorem lemma_regular_subset_fr1tass {α : Type} [Finite α] {R : Language α}
    (hR : R.IsRegular) : IsFr1TASSLang R := by
  rw [isFr1TASSLang_iff]
  obtain ⟨Q, hQ, dfa, hdfa⟩ := Cslib.Language.IsRegular.iff_dfa.mp hR
  obtain ⟨ordα⟩ := nonempty_linearOrder_of_finite α
  exact ⟨WithBot α, Option Q, Finite.of_equiv (Option α) (Equiv.refl _), inferInstance,
    Fr1TASS.ofDAFinAcc ordα dfa, (Fr1TASS.ofDAFinAcc_langAS ordα dfa).trans hdfa⟩

/-- Corollary for Mathlib's `DFA`: every language accepted by a finite Mathlib `DFA` over a
finite alphabet is accepted by a finite AS-mode Fr1TASS. -/
theorem lemma_dfa_subset_fr1tass {α Q : Type} [Finite α] [Finite Q] (M : DFA α Q) :
    IsFr1TASSLang M.accepts := by
  rw [isFr1TASSLang_iff]
  obtain ⟨ordα⟩ := nonempty_linearOrder_of_finite α
  let dfa : DA.FinAcc Q α :=
    { tr := M.step
      start := M.start
      accept := M.accept }
  refine ⟨WithBot α, Option Q, Finite.of_equiv (Option α) (Equiv.refl _), inferInstance,
    Fr1TASS.ofDAFinAcc ordα dfa, ?_⟩
  rw [Fr1TASS.ofDAFinAcc_langAS]
  refine Language.ext fun w => ?_
  rw [Acceptor.mem_language]
  rfl

end Papers.arxiv_2309_02753
