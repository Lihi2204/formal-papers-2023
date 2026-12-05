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
public import Mathlib.Order.WithBot
import Mathlib.Data.Fintype.Option

/-!
# Normal Forms and ET Simulation of AS Mode

This module formalizes Lemmas 1 and 2 of Section 2 (`main.tex:111-126`) of Fazekas and Seki
(`arXiv:2309.02753`), together with sticky-accepting and total non-erasing normal forms used
for Boolean closure properties:

* Lemma 1 (`lem:non-erasing`, `main.tex:112-117`): Every Fr1TASS in AS mode has an equivalent
  non-erasing Fr1TASS with the same states, initial state, and accepting states.
* Lemma 2 (`lem:ETAS`, `main.tex:121-126`): ET simulates AS on all non-empty words (and on all
  words whenever `[] ∈ L(A)_{AS}`), preserving `(Q, q_0, F)`; we also provide a compiling
  counterexample for the empty-word omission when `[] ∉ L(A)_{AS}`.
* Auxiliary normal forms (`toStickyAccept`, `toTotalNonErasing`) preserving `langAS`.

## Main definitions

* `Fr1TASS.toNonErasing`: Non-erasing AS-mode normal form using a new minimum blank symbol `⊥`.
* `Fr1TASS.toET`: ET-mode simulation of an AS-mode machine.
* `Fr1TASS.toStickyAccept`, `Fr1TASS.toTotalNonErasing`: Sticky-accepting and total non-erasing
  normal forms preserving `langAS`.

## Main results

* `Fr1TASS.lemma_non_erasing`: Non-erasing normal form (`main.tex:112-117`).
* `Fr1TASS.lemma_et_simulates_as`, `Fr1TASS.lemma_et_simulates_as_of_nil_mem`,
  `Fr1TASS.lemma_et_simulates_as_counterexample`: ET simulates AS (`main.tex:121-126`).

## References

* S. Z. Fazekas, S. Seki, *Freezing 1-Tag Systems with States*, AFL 2023 / EPTCS 386 (2023),
  arXiv:2309.02753, DOI:10.4204/EPTCS.386.8.
-/

public section

namespace Papers.arxiv_2309_02753

namespace Fr1TASS

variable {α Γ Q : Type*}

/-! ### Lemma 1: Non-erasing normal form (`main.tex:112-117`) -/

/-- Convert `A` into a non-erasing Fr1TASS on `WithBot Γ` by replacing every erasing transition
with writing the new minimum blank symbol `⊥` and adding `⊥/⊥` self-loops (`main.tex:116`). -/
def toNonErasing (A : Fr1TASS α Γ Q) : Fr1TASS α (WithBot Γ) Q where
  ord :=
    let : LinearOrder Γ := A.ord
    inferInstance
  embed := A.embed.trans ⟨WithBot.some, WithBot.coe_injective⟩
  start := A.start
  accept := A.accept
  delta q x :=
    match x with
    | ⊥ => some (q, some ⊥)
    | (a : Γ) =>
      match A.delta q a with
      | none => none
      | some (q', none) => some (q', some ⊥)
      | some (q', some b) => some (q', some (b : WithBot Γ))
  freezing := by
    let : LinearOrder Γ := A.ord
    intro q x q' y h
    cases x with
    | bot =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩
      exact le_rfl
    | coe a =>
      cases hd : A.delta q a with
      | none => simp [hd] at h
      | some p =>
        rcases p with ⟨q₁, ob⟩
        cases ob with
        | none =>
          simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩
          exact bot_le
        | some b =>
          simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩
          exact WithBot.coe_le_coe.mpr (A.freezing q a q₁ b hd)
  acceptEmpty := A.acceptEmpty

theorem toNonErasing_nonErasing (A : Fr1TASS α Γ Q) : A.toNonErasing.NonErasing := by
  rw [nonErasing_iff]
  intro q x q' h
  cases x with
  | bot => simp [toNonErasing] at h
  | coe a =>
    cases hd : A.delta q a with
    | none => simp [toNonErasing, hd] at h
    | some p =>
      rcases p with ⟨q₁, ob⟩
      cases ob <;> simp [toNonErasing, hd] at h

/-- Strip blank symbols `⊥` from a tape over `WithBot Γ`. -/
private def stripBot (u : List (WithBot Γ)) : List Γ :=
  u.filterMap fun
    | ⊥ => none
    | (a : Γ) => some a

private theorem stripBot_map_coe (u : List Γ) :
    stripBot (u.map (WithBot.some : Γ → WithBot Γ)) = u := by
  induction u with
  | nil => rfl
  | cons a rest _ => simp [stripBot]

private theorem stripBot_append (u v : List (WithBot Γ)) :
    stripBot (u ++ v) = stripBot u ++ stripBot v := by
  simp [stripBot, List.filterMap_append]

private theorem stripBot_replicate_bot (k : ℕ) :
    stripBot (List.replicate k (⊥ : WithBot Γ)) = [] := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

private theorem toNonErasing_step_sim {A : Fr1TASS α Γ Q} {c d : Config Q (WithBot Γ)}
    (h : A.toNonErasing.Step c d) :
    A.Steps ⟨c.state, stripBot c.tape⟩ ⟨d.state, stripBot d.tape⟩ := by
  rcases c with ⟨q, tape⟩
  cases tape with
  | nil => exact absurd h (not_step_nil _ _ _)
  | cons x rest =>
    cases x with
    | bot =>
      have hd : d = ⟨q, rest ++ [⊥]⟩ := Option.some.inj h.symm
      subst hd
      have hs : stripBot (rest ++ [⊥]) = stripBot (⊥ :: rest) := by
        simp [stripBot]
      rw [hs]
    | coe a =>
      simp only [step_iff, step?_cons, toNonErasing] at h
      cases hda : A.delta q a with
      | none => simp [hda] at h
      | some p =>
        rcases p with ⟨q', ob⟩
        cases ob with
        | none =>
          simp only [hda, Option.some.injEq] at h
          subst h
          have hs : stripBot (rest ++ [⊥]) = stripBot rest := by
            simp [stripBot]
          rw [hs]
          exact Relation.ReflTransGen.single (step_of_erase hda)
        | some b =>
          simp only [hda, Option.some.injEq] at h
          subst h
          have hs : stripBot (rest ++ [(b : WithBot Γ)]) = stripBot rest ++ [b] := by
            simp [stripBot]
          rw [hs]
          exact Relation.ReflTransGen.single (step_of_write hda)

private theorem toNonErasing_steps_sim {A : Fr1TASS α Γ Q} {c d : Config Q (WithBot Γ)}
    (h : A.toNonErasing.Steps c d) :
    A.Steps ⟨c.state, stripBot c.tape⟩ ⟨d.state, stripBot d.tape⟩ := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.trans (toNonErasing_step_sim hstep)

private theorem toNonErasing_skip_bots (A : Fr1TASS α Γ Q) (q : Q) (k : ℕ)
    (tail : List (WithBot Γ)) :
    A.toNonErasing.Steps ⟨q, List.replicate k ⊥ ++ tail⟩ ⟨q, tail ++ List.replicate k ⊥⟩ := by
  induction k generalizing tail with
  | zero => simpa using Relation.ReflTransGen.refl
  | succ k ih =>
    have hstep : A.toNonErasing.Step ⟨q, ⊥ :: (List.replicate k ⊥ ++ tail)⟩
        ⟨q, (List.replicate k ⊥ ++ tail) ++ [⊥]⟩ :=
      step_of_write (q' := q) (b := ⊥) rfl
    have h1 : A.toNonErasing.Step ⟨q, List.replicate (k + 1) ⊥ ++ tail⟩
        ⟨q, List.replicate k ⊥ ++ (tail ++ [⊥])⟩ := by
      simpa [List.replicate_succ, List.append_assoc] using hstep
    have h2 := ih (tail ++ [⊥])
    have h3 : (tail ++ [⊥]) ++ List.replicate k ⊥ = tail ++ List.replicate (k + 1) ⊥ := by
      simp [List.replicate_succ, List.append_assoc]
    exact Relation.ReflTransGen.head h1 (h3 ▸ h2)

private theorem stripBot_eq_cons_iff {u : List (WithBot Γ)} {a : Γ} {rest : List Γ} :
    stripBot u = a :: rest ↔
      ∃ k tail, u = List.replicate k ⊥ ++ (a : WithBot Γ) :: tail ∧ stripBot tail = rest := by
  induction u with
  | nil => simp [stripBot]
  | cons x xs ih =>
    cases x with
    | bot =>
      have hsb : stripBot (⊥ :: xs) = stripBot xs := rfl
      rw [hsb, ih]
      constructor
      · rintro ⟨k, tail, rfl, htail⟩
        exact ⟨k + 1, tail, by simp [List.replicate_succ], htail⟩
      · rintro ⟨k, tail, heq, htail⟩
        cases k with
        | zero => simp at heq
        | succ k =>
          simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at heq
          exact ⟨k, tail, heq, htail⟩
    | coe b =>
      have hsb : stripBot ((b : WithBot Γ) :: xs) = b :: stripBot xs := rfl
      rw [hsb, List.cons.injEq]
      constructor
      · rintro ⟨rfl, htail⟩
        exact ⟨0, xs, rfl, htail⟩
      · rintro ⟨k, tail, heq, htail⟩
        cases k with
        | zero =>
          simp only [List.replicate_zero, List.nil_append, List.cons.injEq,
            WithBot.coe_eq_coe] at heq
          rcases heq with ⟨rfl, rfl⟩
          exact ⟨rfl, htail⟩
        | succ k =>
          simp [List.replicate_succ] at heq

private theorem toNonErasing_sim_step {A : Fr1TASS α Γ Q} {q q' : Q}
    {u : List (WithBot Γ)} {v' : List Γ}
    (hstep : A.Step ⟨q, stripBot u⟩ ⟨q', v'⟩) :
    ∃ u', A.toNonErasing.Steps ⟨q, u⟩ ⟨q', u'⟩ ∧ stripBot u' = v' := by
  cases hs : stripBot u with
  | nil =>
    rw [hs] at hstep
    exact absurd hstep (not_step_nil _ _ _)
  | cons a rest =>
    rw [hs] at hstep
    obtain ⟨k, tail, rfl, htail⟩ := stripBot_eq_cons_iff.mp hs
    have hskip := toNonErasing_skip_bots A q k ((a : WithBot Γ) :: tail)
    simp only [step_iff, step?_cons] at hstep
    cases hda : A.delta q a with
    | none => simp [hda] at hstep
    | some p =>
      rcases p with ⟨q₁, ob⟩
      cases ob with
      | none =>
        simp only [hda, Option.some.injEq, Config.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        have h1 : A.toNonErasing.Step ⟨q, (a : WithBot Γ) :: (tail ++ List.replicate k ⊥)⟩
            ⟨q₁, (tail ++ List.replicate k ⊥) ++ [⊥]⟩ :=
          step_of_write (by simp [toNonErasing, hda])
        refine ⟨(tail ++ List.replicate k ⊥) ++ [⊥], hskip.tail h1, ?_⟩
        rw [stripBot_append, stripBot_append, htail, stripBot_replicate_bot]
        simp [stripBot]
      | some b =>
        simp only [hda, Option.some.injEq, Config.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        have h1 : A.toNonErasing.Step ⟨q, (a : WithBot Γ) :: (tail ++ List.replicate k ⊥)⟩
            ⟨q₁, (tail ++ List.replicate k ⊥) ++ [(b : WithBot Γ)]⟩ :=
          step_of_write (by simp [toNonErasing, hda])
        refine ⟨(tail ++ List.replicate k ⊥) ++ [(b : WithBot Γ)], hskip.tail h1, ?_⟩
        rw [stripBot_append, stripBot_append, htail, stripBot_replicate_bot]
        simp [stripBot]

private theorem toNonErasing_sim_steps {A : Fr1TASS α Γ Q} {q q' : Q}
    {u : List (WithBot Γ)} {v' : List Γ}
    (hsteps : A.Steps ⟨q, stripBot u⟩ ⟨q', v'⟩) :
    ∃ u', A.toNonErasing.Steps ⟨q, u⟩ ⟨q', u'⟩ ∧ stripBot u' = v' := by
  generalize hc : (⟨q, stripBot u⟩ : Config Q Γ) = c at hsteps
  induction hsteps using Relation.ReflTransGen.head_induction_on generalizing q u with
  | refl =>
    rcases Config.mk.inj hc with ⟨rfl, rfl⟩
    exact ⟨u, .refl, rfl⟩
  | @head c₁ c₂ hstep _ ih =>
    rcases c₂ with ⟨qb, vb⟩
    subst hc
    obtain ⟨u₁, hu₁, hstrip₁⟩ := toNonErasing_sim_step hstep
    obtain ⟨u₂, hu₂, hstrip₂⟩ := ih (q := qb) (u := u₁) (by rw [hstrip₁])
    exact ⟨u₂, hu₁.trans hu₂, hstrip₂⟩

theorem toNonErasing_langAS (A : Fr1TASS α Γ Q) : A.toNonErasing.langAS = A.langAS := by
  refine Language.ext fun w => ?_
  simp only [mem_langAS, acceptsAS_iff]
  have hinit : stripBot (A.toNonErasing.initial w).tape = (A.initial w).tape := by
    have hmap : w.map A.toNonErasing.embed = (w.map A.embed).map WithBot.some := by
      simp [toNonErasing, List.map_map]
    simp only [initial_eq, hmap, stripBot_map_coe]
  constructor
  · rintro (⟨rfl, h⟩ | ⟨qf, hqf, v, hsteps⟩)
    · exact Or.inl ⟨rfl, h⟩
    · have hsim := toNonErasing_steps_sim hsteps
      rw [hinit] at hsim
      exact Or.inr ⟨qf, hqf, stripBot v, hsim⟩
  · rintro (⟨rfl, h⟩ | ⟨qf, hqf, v, hsteps⟩)
    · exact Or.inl ⟨rfl, h⟩
    · have hcfg : A.initial w = ⟨A.start, stripBot (A.toNonErasing.initial w).tape⟩ := by
        rw [hinit]; rfl
      rw [hcfg] at hsteps
      obtain ⟨u', hu', _⟩ := toNonErasing_sim_steps hsteps
      exact Or.inr ⟨qf, hqf, u', hu'⟩

/-- **Lemma 1 (`lem:non-erasing`, `main.tex:112-117`)**: Every Fr1TASS in AS mode has an equivalent
non-erasing Fr1TASS over an extended finite tape alphabet with the same state set, start state,
and accepting states. -/
theorem lemma_non_erasing.{u, v, w} {α : Type u} {Γ₁ : Type v} {Q₁ : Type w}
    [Finite Γ₁] (A : Fr1TASS α Γ₁ Q₁) :
    ∃ (Γ₂ : Type v) (_ : Finite Γ₂) (B : Fr1TASS α Γ₂ Q₁),
      B.start = A.start ∧ B.accept = A.accept ∧ B.NonErasing ∧ B.langAS = A.langAS :=
  ⟨WithBot Γ₁, Finite.of_equiv (Option Γ₁) (Equiv.refl _), A.toNonErasing, rfl, rfl,
    A.toNonErasing_nonErasing, A.toNonErasing_langAS⟩

/-! ### Lemma 2: ET simulates AS (`main.tex:121-126`) -/

/-- Counterexample to the literal wording of Lemma 2 (`lem:ETAS`, `main.tex:121-123`) when the
empty word is not accepted in AS mode: for an AS machine accepting `0` (`∅`), no Fr1TASS can
accept `0` in ET mode because every Fr1TASS accepts `[]` by reflexivity of `→_M^*`. -/
theorem lemma_et_simulates_as_counterexample :
    ∃ (A : Fr1TASS Unit Unit Unit),
      A.langAS = 0 ∧ ∀ (Γ₂ Q₂ : Type) (B : Fr1TASS Unit Γ₂ Q₂), B.langET ≠ A.langAS := by
  let A : Fr1TASS Unit Unit Unit :=
    { ord := inferInstance
      embed := Function.Embedding.refl Unit
      start := ()
      accept := ∅
      delta := fun _ _ => none
      freezing := fun _ _ _ _ h => by simp at h
      acceptEmpty := false }
  refine ⟨A, ?_, ?_⟩
  · refine Language.ext fun w => ?_
    simp only [mem_langAS, acceptsAS_iff, Language.notMem_zero, iff_false]
    simp [A]
  · intro Γ₂ Q₂ B hEq
    have hnil : ([] : List Unit) ∈ B.langET := B.nil_mem_langET
    rw [hEq, mem_langAS, acceptsAS_iff] at hnil
    simp [A] at hnil

/-- ET-mode simulator of an AS-mode Fr1TASS `A` (`main.tex:125`): first pass to the non-erasing
normal form `A.toNonErasing`, then replace all transitions from accepting states by erasing
self-loops. -/
noncomputable def toET (A : Fr1TASS α Γ Q) : Fr1TASS α (WithBot Γ) Q where
  ord := A.toNonErasing.ord
  embed := A.toNonErasing.embed
  start := A.start
  accept := A.accept
  delta q x := by
    classical
    exact if q ∈ A.accept then some (q, none) else A.toNonErasing.delta q x
  freezing := by
    classical
    intro q x q' y h
    split_ifs at h with hq
    · simp at h
    · exact A.toNonErasing.freezing q x q' y h
  acceptEmpty := A.acceptEmpty

private theorem toET_erase_all {A : Fr1TASS α Γ Q} {qf : Q} (hqf : qf ∈ A.accept)
    (v : List (WithBot Γ)) : A.toET.Steps ⟨qf, v⟩ ⟨qf, []⟩ := by
  induction v with
  | nil => exact .refl
  | cons x rest ih =>
    have hstep : A.toET.Step ⟨qf, x :: rest⟩ ⟨qf, rest⟩ := by
      apply step_of_erase
      simp [toET, hqf]
    exact Relation.ReflTransGen.head hstep ih

private theorem toET_step_of_not_accept {A : Fr1TASS α Γ Q} {c d : Config Q (WithBot Γ)}
    (hc : c.state ∉ A.accept) (h : A.toNonErasing.Step c d) : A.toET.Step c d := by
  rcases c with ⟨q, tape⟩
  cases tape with
  | nil => exact absurd h (not_step_nil _ _ _)
  | cons x rest =>
    simpa [step_iff, step?_cons, toET, hc] using h

private theorem toNonErasing_step_of_toET {A : Fr1TASS α Γ Q} {c d : Config Q (WithBot Γ)}
    (hc : c.state ∉ A.accept) (h : A.toET.Step c d) : A.toNonErasing.Step c d := by
  rcases c with ⟨q, tape⟩
  cases tape with
  | nil => exact absurd h (not_step_nil _ _ _)
  | cons x rest =>
    simpa [step_iff, step?_cons, toET, hc] using h

private theorem exists_first_accept_run {A : Fr1TASS α Γ Q} {c : Config Q (WithBot Γ)}
    {n : ℕ} {d : Config Q (WithBot Γ)} (hrun : A.toNonErasing.run n c = some d)
    (hd : d.state ∈ A.accept) :
    ∃ m ≤ n, ∃ dm, A.toNonErasing.run m c = some dm ∧ dm.state ∈ A.accept ∧
      ∀ k < m, ∀ ck, A.toNonErasing.run k c = some ck → ck.state ∉ A.accept := by
  classical
  have hex : ∃ m, ∃ dm, A.toNonErasing.run m c = some dm ∧ dm.state ∈ A.accept :=
    ⟨n, d, hrun, hd⟩
  let m := Nat.find hex
  obtain ⟨dm, hdm, hdm_acc⟩ := Nat.find_spec hex
  have hm_le : m ≤ n := Nat.find_min' hex ⟨d, hrun, hd⟩
  refine ⟨m, hm_le, dm, hdm, hdm_acc, ?_⟩
  intro k hk ck hck hck_acc
  exact Nat.find_min hex hk ⟨ck, hck, hck_acc⟩

private theorem toET_run_of_toNonErasing_run {A : Fr1TASS α Γ Q} {c d : Config Q (WithBot Γ)}
    {m : ℕ} (hrun : A.toNonErasing.run m c = some d)
    (havoid : ∀ k < m, ∀ ck, A.toNonErasing.run k c = some ck → ck.state ∉ A.accept) :
    A.toET.run m c = some d := by
  induction m generalizing c with
  | zero => exact hrun
  | succ m ih =>
    rw [run_succ] at hrun ⊢
    cases hs : A.toNonErasing.step? c with
    | none => simp [hs] at hrun
    | some c' =>
      simp only [hs, Option.bind_some] at hrun
      have hc_not : c.state ∉ A.accept := havoid 0 (Nat.succ_pos m) c rfl
      have hstep : A.toET.step? c = some c' := toET_step_of_not_accept hc_not hs
      rw [hstep, Option.bind_some]
      apply ih hrun
      intro k hk ck hck
      exact havoid (k + 1) (Nat.succ_lt_succ hk) ck (by simp [run_succ, hs, hck])

private theorem toNonErasing_steps_and_accept_of_toET_erase {A : Fr1TASS α Γ Q}
    {c d : Config Q (WithBot Γ)} (hsteps : A.toET.Steps c d)
    (hlen : d.tape.length < c.tape.length) :
    ∃ qf ∈ A.accept, ∃ v, A.toNonErasing.Steps c ⟨qf, v⟩ := by
  induction hsteps using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd hlen (Nat.lt_irrefl _)
  | @head c₁ c₂ hstep _ ih =>
    by_cases hacc : c₁.state ∈ A.accept
    · exact ⟨c₁.state, hacc, c₁.tape, .refl⟩
    · have hne_step : A.toNonErasing.Step c₁ c₂ := toNonErasing_step_of_toET hacc hstep
      have heq_len : c₂.tape.length = c₁.tape.length :=
        length_eq_of_step_nonErasing A.toNonErasing_nonErasing hne_step
      obtain ⟨qf, hqf, v, hv⟩ := ih (heq_len.symm ▸ hlen)
      exact ⟨qf, hqf, v, .head hne_step hv⟩

theorem toET_langET (A : Fr1TASS α Γ Q) : A.toET.langET = A.langAS + 1 := by
  refine Language.ext fun w => ?_
  simp only [mem_langET, Language.mem_add, mem_langAS, Language.mem_one]
  by_cases hw : w = []
  · subst hw
    exact iff_of_true (mem_langET.mp A.toET.nil_mem_langET) (Or.inr rfl)
  · simp only [hw, or_false]
    rw [← mem_langAS, ← A.toNonErasing_langAS, mem_langAS, acceptsAS_of_ne_nil hw, acceptsET_iff]
    constructor
    · rintro ⟨q, hsteps⟩
      have hlen : (⟨q, []⟩ : Config Q (WithBot Γ)).tape.length <
          (A.toET.initial w).tape.length := by
        simp [initial_eq, List.length_pos_iff_ne_nil.mpr hw]
      exact toNonErasing_steps_and_accept_of_toET_erase hsteps hlen
    · rintro ⟨qf, hqf, v, hsteps⟩
      obtain ⟨n, hrun⟩ := exists_run_of_steps hsteps
      obtain ⟨m, _, dm, hdm, hdm_acc, havoid⟩ := exists_first_accept_run hrun hqf
      have hrun_et : A.toET.run m (A.toET.initial w) = some dm :=
        toET_run_of_toNonErasing_run hdm havoid
      exact ⟨dm.state, (steps_of_run hrun_et).trans (toET_erase_all hdm_acc dm.tape)⟩

/-- **Lemma 2 (`lem:ETAS`, `main.tex:121-126`, repaired)**: Every AS-mode Fr1TASS `A` can be
simulated by an ET-mode Fr1TASS `B` with the same states, start state, and accepting states,
satisfying `L(B)_{ET} = L(A)_{AS} + 1` (agreeing with `L(A)_{AS}` on all non-empty words). -/
theorem lemma_et_simulates_as.{u, v, w} {α : Type u} {Γ₁ : Type v} {Q₁ : Type w}
    [Finite Γ₁] (A : Fr1TASS α Γ₁ Q₁) :
    ∃ (Γ₂ : Type v) (_ : Finite Γ₂) (B : Fr1TASS α Γ₂ Q₁),
      B.start = A.start ∧ B.accept = A.accept ∧
        B.langET = A.langAS + 1 ∧ ∀ w ≠ [], w ∈ B.langET ↔ w ∈ A.langAS := by
  refine ⟨WithBot Γ₁, Finite.of_equiv (Option Γ₁) (Equiv.refl _), A.toET, rfl, rfl,
    A.toET_langET, fun w hw => ?_⟩
  rw [A.toET_langET, Language.mem_add, Language.mem_one]
  simp [hw]

/-- **Lemma 2 (`lem:ETAS`, `main.tex:121-126`, exact equality when `[] ∈ L(A)_{AS}`)**:
When `[] ∈ L(A)_{AS}`, the ET-mode machine `B` satisfies `L(B)_{ET} = L(A)_{AS}` literally. -/
theorem lemma_et_simulates_as_of_nil_mem.{u, v, w} {α : Type u} {Γ₁ : Type v} {Q₁ : Type w}
    [Finite Γ₁] (A : Fr1TASS α Γ₁ Q₁) (hnil : ([] : List α) ∈ A.langAS) :
    ∃ (Γ₂ : Type v) (_ : Finite Γ₂) (B : Fr1TASS α Γ₂ Q₁),
      B.start = A.start ∧ B.accept = A.accept ∧ B.langET = A.langAS := by
  refine ⟨WithBot Γ₁, Finite.of_equiv (Option Γ₁) (Equiv.refl _), A.toET, rfl, rfl, ?_⟩
  refine Language.ext fun w => ?_
  rw [A.toET_langET, Language.mem_add, Language.mem_one]
  constructor
  · rintro (h | rfl)
    · exact h
    · exact hnil
  · exact Or.inl

/-! ### Sticky-accepting and total non-erasing normal forms -/

/-- Turn every accepting state of a non-erasing Fr1TASS into a non-erasing self-loop, preserving
`NonErasing` and `langAS`. -/
noncomputable def toStickyAccept (A : Fr1TASS α Γ Q) : Fr1TASS α Γ Q where
  ord := A.ord
  embed := A.embed
  start := A.start
  accept := A.accept
  delta q a := by
    classical
    exact if q ∈ A.accept then some (q, some a) else A.delta q a
  freezing := by
    classical
    intro q a q' b h
    split_ifs at h with hq
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩
      exact A.ord.le_refl a
    · exact A.freezing q a q' b h
  acceptEmpty := A.acceptEmpty

theorem toStickyAccept_embed (A : Fr1TASS α Γ Q) (a : α) :
    A.toStickyAccept.embed a = A.embed a := by rfl

theorem toStickyAccept_start (A : Fr1TASS α Γ Q) : A.toStickyAccept.start = A.start := by rfl

theorem toStickyAccept_accept (A : Fr1TASS α Γ Q) : A.toStickyAccept.accept = A.accept := by rfl

theorem toStickyAccept_acceptEmpty (A : Fr1TASS α Γ Q) :
    A.toStickyAccept.acceptEmpty = A.acceptEmpty := by rfl

theorem toStickyAccept_delta_of_mem {A : Fr1TASS α Γ Q} {q : Q} (hq : q ∈ A.accept) (x : Γ) :
    A.toStickyAccept.delta q x = some (q, some x) := by
  simp [toStickyAccept, hq]

theorem toStickyAccept_delta_of_not_mem {A : Fr1TASS α Γ Q} {q : Q} (hq : q ∉ A.accept) (x : Γ) :
    A.toStickyAccept.delta q x = A.delta q x := by
  simp [toStickyAccept, hq]

theorem toStickyAccept_nonErasing {A : Fr1TASS α Γ Q} (hne : A.NonErasing) :
    A.toStickyAccept.NonErasing := by
  classical
  rw [nonErasing_iff] at hne ⊢
  intro q a q' h
  simp only [toStickyAccept] at h
  split_ifs at h with hq
  · simp at h
  · exact hne q a q' h

theorem toStickyAccept_step_of_accept {A : Fr1TASS α Γ Q} {q : Q} (hq : q ∈ A.accept)
    {a : Γ} {rest : List Γ} :
    A.toStickyAccept.Step ⟨q, a :: rest⟩ ⟨q, rest ++ [a]⟩ := by
  apply step_of_write
  simp [toStickyAccept, hq]

theorem toStickyAccept_run_mem_accept {A : Fr1TASS α Γ Q} {q : Q} (hq : q ∈ A.accept)
    {v : List Γ} (hv : v ≠ []) (k : ℕ) :
    ∃ v', A.toStickyAccept.run k ⟨q, v⟩ = some ⟨q, v'⟩ ∧ v'.length = v.length := by
  induction k generalizing v with
  | zero => exact ⟨v, rfl, rfl⟩
  | succ k ih =>
    cases v with
    | nil => exact absurd rfl hv
    | cons a rest =>
      have hstep : A.toStickyAccept.step? ⟨q, a :: rest⟩ = some ⟨q, rest ++ [a]⟩ :=
        toStickyAccept_step_of_accept hq
      have hne : rest ++ [a] ≠ [] := by simp
      obtain ⟨v', hv', hlen⟩ := ih hne
      refine ⟨v', ?_, by simpa using hlen⟩
      rw [run_succ, hstep, Option.bind_some, hv']

theorem toStickyAccept_langAS (A : Fr1TASS α Γ Q) : A.toStickyAccept.langAS = A.langAS := by
  refine Language.ext fun w => ?_
  simp only [mem_langAS, acceptsAS_iff]
  constructor
  · rintro (⟨rfl, h⟩ | ⟨qf, hqf, v, hsteps⟩)
    · exact Or.inl ⟨rfl, h⟩
    · refine Or.inr ?_
      have haux : ∀ {c : Config Q Γ}, A.toStickyAccept.Steps c ⟨qf, v⟩ →
          ∃ qf' ∈ A.accept, ∃ v', A.Steps c ⟨qf', v'⟩ := by
        intro c hst
        induction hst using Relation.ReflTransGen.head_induction_on with
        | refl => exact ⟨qf, hqf, v, .refl⟩
        | @head c₁ c₂ hstep _ ih =>
          by_cases hc : c₁.state ∈ A.accept
          · exact ⟨c₁.state, hc, c₁.tape, .refl⟩
          · have hAstep : A.Step c₁ c₂ := by
              rcases c₁ with ⟨q₁, tape₁⟩
              cases tape₁ with
              | nil => exact absurd hstep (not_step_nil _ _ _)
              | cons a rest => simpa [step_iff, step?_cons, toStickyAccept, hc] using hstep
            obtain ⟨qf', hqf', v', hv'⟩ := ih
            exact ⟨qf', hqf', v', .head hAstep hv'⟩
      exact haux hsteps
  · rintro (⟨rfl, h⟩ | ⟨qf, hqf, v, hsteps⟩)
    · exact Or.inl ⟨rfl, h⟩
    · refine Or.inr ?_
      have haux : ∀ {c : Config Q Γ}, A.Steps c ⟨qf, v⟩ →
          ∃ qf' ∈ A.accept, ∃ v', A.toStickyAccept.Steps c ⟨qf', v'⟩ := by
        intro c hst
        induction hst using Relation.ReflTransGen.head_induction_on with
        | refl => exact ⟨qf, hqf, v, .refl⟩
        | @head c₁ c₂ hstep _ ih =>
          by_cases hc : c₁.state ∈ A.accept
          · exact ⟨c₁.state, hc, c₁.tape, .refl⟩
          · have hSstep : A.toStickyAccept.Step c₁ c₂ := by
              rcases c₁ with ⟨q₁, tape₁⟩
              cases tape₁ with
              | nil => exact absurd hstep (not_step_nil _ _ _)
              | cons a rest => simpa [step_iff, step?_cons, toStickyAccept, hc] using hstep
            obtain ⟨qf', hqf', v', hv'⟩ := ih
            exact ⟨qf', hqf', v', .head hSstep hv'⟩
      exact haux hsteps

/-- Complete a non-erasing Fr1TASS `A` with a non-accepting sink state `none : Option Q`,
redirecting undefined transitions to `none` with non-erasing self-loops. -/
def toTotalNonErasing (A : Fr1TASS α Γ Q) : Fr1TASS α (WithBot Γ) (Option Q) where
  ord := A.toNonErasing.ord
  embed := A.toNonErasing.embed
  start := some A.start
  accept := { s | ∃ q ∈ A.accept, s = some q }
  delta s x :=
    match s with
    | none => some (none, some x)
    | some q =>
      match A.toNonErasing.delta q x with
      | none => some (none, some x)
      | some (q', ob) => some (some q', ob)
  freezing := by
    intro s x s' y h
    cases s with
    | none =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩
      exact A.toNonErasing.ord.le_refl x
    | some q =>
      cases hd : A.toNonErasing.delta q x with
      | none =>
        simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩
        exact A.toNonErasing.ord.le_refl x
      | some p =>
        rcases p with ⟨q', ob⟩
        cases ob with
        | none => simp [hd] at h
        | some b =>
          simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩
          exact A.toNonErasing.freezing q x q' b hd
  acceptEmpty := A.acceptEmpty

theorem toTotalNonErasing_embed (A : Fr1TASS α Γ Q) (a : α) :
    A.toTotalNonErasing.embed a = (A.embed a : WithBot Γ) := by rfl

theorem toTotalNonErasing_start (A : Fr1TASS α Γ Q) :
    A.toTotalNonErasing.start = some A.start := by rfl

theorem toTotalNonErasing_mem_accept (A : Fr1TASS α Γ Q) (s : Option Q) :
    s ∈ A.toTotalNonErasing.accept ↔ ∃ q ∈ A.accept, s = some q := by rfl

theorem toTotalNonErasing_acceptEmpty (A : Fr1TASS α Γ Q) :
    A.toTotalNonErasing.acceptEmpty = A.acceptEmpty := by rfl

theorem toTotalNonErasing_delta_none (A : Fr1TASS α Γ Q) (x : WithBot Γ) :
    A.toTotalNonErasing.delta none x = some (none, some x) := by rfl

theorem toTotalNonErasing_delta_some_bot (A : Fr1TASS α Γ Q) (q : Q) :
    A.toTotalNonErasing.delta (some q) ⊥ = some (some q, some ⊥) := by rfl

theorem toTotalNonErasing_delta_some_coe (A : Fr1TASS α Γ Q) (q : Q) (x : Γ) :
    A.toTotalNonErasing.delta (some q) (x : WithBot Γ) =
      match A.delta q x with
      | none => some (none, some (x : WithBot Γ))
      | some (q', none) => some (some q', some ⊥)
      | some (q', some y) => some (some q', some (y : WithBot Γ)) := by
  cases h : A.delta q x with
  | none => simp [toTotalNonErasing, toNonErasing, h]
  | some p =>
    rcases p with ⟨q', ob⟩
    cases ob <;> simp [toTotalNonErasing, toNonErasing, h]

theorem toTotalNonErasing_nonErasing (A : Fr1TASS α Γ Q) :
    A.toTotalNonErasing.NonErasing := by
  rw [nonErasing_iff]
  have hne := nonErasing_iff.mp A.toNonErasing_nonErasing
  intro s x s' h
  cases s with
  | none => simp [toTotalNonErasing] at h
  | some q =>
    cases hd : A.toNonErasing.delta q x with
    | none => simp [toTotalNonErasing, hd] at h
    | some p =>
      rcases p with ⟨q', ob⟩
      cases ob with
      | none => exact absurd hd (hne q x q')
      | some b => simp [toTotalNonErasing, hd] at h

theorem toTotalNonErasing_total (A : Fr1TASS α Γ Q) (s : Option Q) (x : WithBot Γ) :
    ∃ s' y, A.toTotalNonErasing.delta s x = some (s', some y) := by
  have hne := nonErasing_iff.mp A.toNonErasing_nonErasing
  cases s with
  | none => exact ⟨none, x, rfl⟩
  | some q =>
    cases hd : A.toNonErasing.delta q x with
    | none => exact ⟨none, x, by simp [toTotalNonErasing, hd]⟩
    | some p =>
      rcases p with ⟨q', ob⟩
      cases ob with
      | none => exact absurd hd (hne q x q')
      | some b => exact ⟨some q', b, by simp [toTotalNonErasing, hd]⟩

theorem toTotalNonErasing_run_isSome (A : Fr1TASS α Γ Q) {s : Option Q}
    {u : List (WithBot Γ)} (hu : u ≠ []) (n : ℕ) :
    ∃ d, A.toTotalNonErasing.run n ⟨s, u⟩ = some d ∧ d.tape.length = u.length := by
  induction n generalizing s u with
  | zero => exact ⟨⟨s, u⟩, rfl, rfl⟩
  | succ n ih =>
    cases u with
    | nil => exact absurd rfl hu
    | cons x rest =>
      obtain ⟨s', y, hd⟩ := A.toTotalNonErasing_total s x
      have hstep : A.toTotalNonErasing.step? ⟨s, x :: rest⟩ = some ⟨s', rest ++ [y]⟩ :=
        step?_cons_write hd
      have hne : rest ++ [y] ≠ [] := by simp
      obtain ⟨d, hdrun, hlen⟩ := ih hne
      refine ⟨d, ?_, by simpa using hlen⟩
      rw [run_succ, hstep, Option.bind_some, hdrun]

private theorem toTotalNonErasing_sink_stays {A : Fr1TASS α Γ Q} {u : List (WithBot Γ)}
    {d : Config (Option Q) (WithBot Γ)} (h : A.toTotalNonErasing.Steps ⟨none, u⟩ d) :
    d.state = none := by
  generalize hc : (⟨none, u⟩ : Config (Option Q) (WithBot Γ)) = c at h
  induction h using Relation.ReflTransGen.head_induction_on generalizing u with
  | refl => exact congrArg Config.state hc.symm
  | @head c₁ c₂ hstep _ ih =>
    subst hc
    cases u with
    | nil => exact absurd hstep (not_step_nil _ _ _)
    | cons x rest =>
      have hc₂ : c₂ = ⟨none, rest ++ [x]⟩ := Option.some.inj hstep.symm
      exact ih hc₂.symm

theorem toTotalNonErasing_langAS (A : Fr1TASS α Γ Q) :
    A.toTotalNonErasing.langAS = A.langAS := by
  rw [← A.toNonErasing_langAS]
  refine Language.ext fun w => ?_
  simp only [mem_langAS, acceptsAS_iff]
  have hne := nonErasing_iff.mp A.toNonErasing_nonErasing
  constructor
  · rintro (⟨rfl, h⟩ | ⟨sf, ⟨qf, hqf, rfl⟩, v, hsteps⟩)
    · exact Or.inl ⟨rfl, h⟩
    · refine Or.inr ⟨qf, hqf, v, ?_⟩
      have haux : ∀ {q : Q} {u : List (WithBot Γ)},
          A.toTotalNonErasing.Steps ⟨some q, u⟩ ⟨some qf, v⟩ →
          A.toNonErasing.Steps ⟨q, u⟩ ⟨qf, v⟩ := by
        intro q u hst
        generalize hc' : (⟨some q, u⟩ : Config (Option Q) (WithBot Γ)) = c' at hst
        induction hst using Relation.ReflTransGen.head_induction_on generalizing q u with
        | refl =>
          rcases Config.mk.inj hc' with ⟨hq, rfl⟩
          exact Option.some.inj hq ▸ .refl
        | @head c₁ c₂ hstep hrest ih =>
          subst hc'
          cases u with
          | nil => exact absurd hstep (not_step_nil _ _ _)
          | cons x rest =>
            simp only [step_iff, step?_cons, toTotalNonErasing] at hstep
            cases hda : A.toNonErasing.delta q x with
            | none =>
              simp only [hda, Option.some.injEq] at hstep
              subst hstep
              have hbad := toTotalNonErasing_sink_stays hrest
              simp at hbad
            | some p =>
              rcases p with ⟨q', ob⟩
              cases ob with
              | none => exact absurd hda (hne q x q')
              | some b =>
                simp only [hda, Option.some.injEq] at hstep
                subst hstep
                exact .head (step_of_write hda) (ih rfl)
      exact haux hsteps
  · rintro (⟨rfl, h⟩ | ⟨qf, hqf, v, hsteps⟩)
    · exact Or.inl ⟨rfl, h⟩
    · refine Or.inr ⟨some qf, ⟨qf, hqf, rfl⟩, v, ?_⟩
      have haux : ∀ {c d : Config Q (WithBot Γ)},
          A.toNonErasing.Steps c d →
          A.toTotalNonErasing.Steps ⟨some c.state, c.tape⟩ ⟨some d.state, d.tape⟩ := by
        intro c d hst
        induction hst with
        | refl => exact .refl
        | @tail b c _ hstep ih =>
          rcases b with ⟨qb, vb⟩
          cases vb with
          | nil => exact absurd hstep (not_step_nil _ _ _)
          | cons x rest =>
            simp only [step_iff, step?_cons] at hstep
            cases hda : A.toNonErasing.delta qb x with
            | none => simp [hda] at hstep
            | some p =>
              rcases p with ⟨q', ob⟩
              cases ob with
              | none => exact absurd hda (hne qb x q')
              | some b' =>
                simp only [hda, Option.some.injEq] at hstep
                subst hstep
                exact ih.tail (step_of_write (by simp [toTotalNonErasing, hda]))
      exact haux hsteps

end Fr1TASS

end Papers.arxiv_2309_02753
