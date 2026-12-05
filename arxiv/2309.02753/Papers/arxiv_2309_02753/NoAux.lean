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
public import Papers.arxiv_2309_02753.Examples
import Mathlib.Tactic.FinCases

/-!
# Fr1TASS Without Auxiliary Symbols

This module formalizes Section 6 (`main.tex:660-730`) of Fazekas and Seki (`arXiv:2309.02753`),
studying freezing 1-tag systems with states that have no auxiliary symbols (`Σ = Γ`, modeled by
`Fr1TASS.NoAux` or `Fr1TASS α α Q`).

## Main definitions

* `langAB`: The language `{w ∈ {a, b}^* | |w|_b ≤ |w|_a ≤ |w|_b + 1}` (`main.tex:671`).
* `abNoAuxETFr1TASS`: The 2-state no-auxiliary-symbol ET-mode Fr1TASS from Figure `fig:abnoaux`
  (`main.tex:673-700`).
* `langPal`: The language of binary palindromes `{w ∈ {a, b}^* | w = w^R}` (`main.tex:722`).

## Main results

* `lemma_unary_noAux_ET`: Every unary no-aux Fr1TASS in ET mode accepts either `{a^n | n ≤ E}`
  for some `E : ℕ` or `a^*` (`main.tex:664-669`).
* `lemma_unary_noAux_AS_counterexample_empty` and `lemma_unary_noAux_AS_counterexample_empty_flag`:
  Counterexamples showing that the literal AS-mode claim `{a^n | n ≥ k}` in `main.tex:665` omits
  `∅`, `{[]}`, and `{[]} ∪ {a^n | n ≥ k}` (when `acceptEmpty = true` per `main.tex:109`).
* `lemma_unary_noAux_AS`: Exact repaired classification of unary no-aux AS-mode languages.
* `corollary_noAux_AS_ET_incomparable`: AS and ET modes are incomparable without auxiliary symbols
  even over a unary alphabet (`main.tex:662-663`).
* `abNoAuxETFr1TASS_langET`: Figure `fig:abnoaux` accepts `langAB` in ET mode without auxiliary
  symbols (`main.tex:671-700`).
* `noAux_acceptsAS_right_ideal`: Computation flattening (`fig:flattening`, `main.tex:702-717`):
  any no-aux AS-mode Fr1TASS accepting a nonempty word accepts a full right ideal `w' · Σ^*`.
* `lemma_noAux_not_langAB`: No no-aux Fr1TASS accepts `langAB` in AS mode (`main.tex:709-717`).
* `theorem_noAux_not_langPal`: No no-aux Fr1TASS accepts `langPal` in AS mode (`main.tex:724-730`,
  under Section 6's standing no-auxiliary-symbols hypothesis `main.tex:661, 722`).

## References

* S. Z. Fazekas, S. Seki, *Freezing 1-Tag Systems with States*, AFL 2023 / EPTCS 386 (2023),
  arXiv:2309.02753, DOI:10.4204/EPTCS.386.8.
-/

public section

namespace Papers.arxiv_2309_02753

/-! ### Unary no-auxiliary-symbol Fr1TASS (`main.tex:664-669`) -/

/-- Deterministic trace of a unary no-aux Fr1TASS starting from `A.start`, recording at step `t`
the triple `(state, erasedCount, minInputLen)` needed to reach step `t`. -/
private def unaryTrace {Q : Type*} (A : Fr1TASS Unit Unit Q) : ℕ → Option (Q × ℕ × ℕ)
  | 0 => some (A.start, 0, 0)
  | t + 1 =>
    match unaryTrace A t with
    | none => none
    | some (q, e, m) =>
      match A.delta q () with
      | none => none
      | some (q', none) => some (q', e + 1, max m (e + 1))
      | some (q', some ()) => some (q', e, max m (e + 1))

private theorem unaryTrace_bounds {Q : Type*} (A : Fr1TASS Unit Unit Q) :
    ∀ t q e m, unaryTrace A t = some (q, e, m) → e ≤ m ∧ m ≤ e + 1 := by
  intro t
  induction t with
  | zero =>
    intro q e m h
    simp only [unaryTrace, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl, rfl⟩
    exact ⟨le_rfl, Nat.zero_le 1⟩
  | succ t ih =>
    intro q e m h
    simp only [unaryTrace] at h
    cases ht : unaryTrace A t with
    | none => simp [ht] at h
    | some triple =>
      rcases triple with ⟨q₀, e₀, m₀⟩
      obtain ⟨hle, hge⟩ := ih q₀ e₀ m₀ ht
      rw [ht] at h
      dsimp only at h
      cases hd : A.delta q₀ () with
      | none => simp [hd] at h
      | some res =>
        rcases res with ⟨q₁, opt⟩
        rw [hd] at h
        cases opt with
        | none =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl, rfl⟩
          omega
        | some u =>
          cases u
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl, rfl⟩
          omega

private theorem list_unit_eq_replicate (w : List Unit) :
    w = List.replicate w.length () := by
  induction w with
  | nil => rfl
  | cons u rest ih =>
    cases u
    simp only [List.length_cons, List.replicate_succ]
    exact congrArg (List.cons ()) ih

private theorem unary_embed_eq_id {Q : Type*} (A : Fr1TASS Unit Unit Q) (u : Unit) :
    A.embed u = () := rfl

private theorem unary_initial_replicate {Q : Type*} (A : Fr1TASS Unit Unit Q) (n : ℕ) :
    A.initial (List.replicate n ()) = ⟨A.start, List.replicate n ()⟩ := by
  simp only [Fr1TASS.initial_eq, List.map_replicate, unary_embed_eq_id]

private theorem unaryTrace_run_iff {Q : Type*} (A : Fr1TASS Unit Unit Q) (n : ℕ) :
    ∀ t c, A.run t (A.initial (List.replicate n ())) = some c ↔
      ∃ q e m, unaryTrace A t = some (q, e, m) ∧ m ≤ n ∧
        c = ⟨q, List.replicate (n - e) ()⟩ := by
  intro t
  induction t with
  | zero =>
    intro c
    simp only [Fr1TASS.run_zero, Option.some.injEq, unaryTrace, Prod.mk.injEq,
      unary_initial_replicate]
    constructor
    · intro h
      refine ⟨A.start, 0, 0, ⟨rfl, rfl, rfl⟩, Nat.zero_le n, ?_⟩
      simpa using h.symm
    · rintro ⟨q, e, m, ⟨rfl, rfl, rfl⟩, _, rfl⟩
      simp
  | succ t ih =>
    intro c
    rw [Fr1TASS.run_succ']
    constructor
    · intro h
      cases hr : A.run t (A.initial (List.replicate n ())) with
      | none => simp [hr] at h
      | some c₀ =>
        rw [hr, Option.bind_some] at h
        obtain ⟨q₀, e₀, m₀, ht, hm₀, rfl⟩ := (ih c₀).mp hr
        cases hne : n - e₀ with
        | zero =>
          rw [hne, List.replicate_zero, Fr1TASS.step?_nil] at h
          exact nomatch h
        | succ k =>
          rw [hne, List.replicate_succ] at h
          have he₁ : e₀ + 1 ≤ n := by omega
          cases hd : A.delta q₀ () with
          | none =>
            simp [Fr1TASS.step?_cons, hd] at h
          | some res =>
            rcases res with ⟨q₁, opt⟩
            cases opt with
            | none =>
              rw [Fr1TASS.step?_cons_erase hd] at h
              injection h with hc
              refine ⟨q₁, e₀ + 1, max m₀ (e₀ + 1), ?_, max_le hm₀ he₁, ?_⟩
              · simp [unaryTrace, ht, hd]
              · rw [← hc]
                congr 1
                have hk : k = n - (e₀ + 1) := by omega
                rw [hk]
            | some u =>
              cases u
              rw [Fr1TASS.step?_cons_write hd] at h
              injection h with hc
              refine ⟨q₁, e₀, max m₀ (e₀ + 1), ?_, max_le hm₀ he₁, ?_⟩
              · simp [unaryTrace, ht, hd]
              · rw [← hc]
                congr 1
                rw [← List.replicate_succ', ← hne]
    · rintro ⟨q₁, e₁, m₁, htr, hm₁, rfl⟩
      simp only [unaryTrace] at htr
      cases ht : unaryTrace A t with
      | none => simp [ht] at htr
      | some triple =>
        rcases triple with ⟨q₀, e₀, m₀⟩
        rw [ht] at htr
        dsimp only at htr
        cases hd : A.delta q₀ () with
        | none => simp [hd] at htr
        | some res =>
          rcases res with ⟨q', opt⟩
          rw [hd] at htr
          cases opt with
          | none =>
            simp only [Option.some.injEq, Prod.mk.injEq] at htr
            rcases htr with ⟨rfl, rfl, rfl⟩
            have hm₀ : m₀ ≤ n := le_trans (le_max_left _ _) hm₁
            have he₁ : e₀ + 1 ≤ n := le_trans (le_max_right _ _) hm₁
            have hrun : A.run t (A.initial (List.replicate n ())) =
                some ⟨q₀, List.replicate (n - e₀) ()⟩ :=
              (ih _).mpr ⟨q₀, e₀, m₀, ht, hm₀, rfl⟩
            rw [hrun, Option.bind_some]
            have hsub : n - e₀ = (n - (e₀ + 1)) + 1 := by omega
            rw [hsub, List.replicate_succ, Fr1TASS.step?_cons_erase hd]
          | some u =>
            cases u
            simp only [Option.some.injEq, Prod.mk.injEq] at htr
            rcases htr with ⟨rfl, rfl, rfl⟩
            have hm₀ : m₀ ≤ n := le_trans (le_max_left _ _) hm₁
            have he₁ : e₀ + 1 ≤ n := le_trans (le_max_right _ _) hm₁
            have hrun : A.run t (A.initial (List.replicate n ())) =
                some ⟨q₀, List.replicate (n - e₀) ()⟩ :=
              (ih _).mpr ⟨q₀, e₀, m₀, ht, hm₀, rfl⟩
            rw [hrun, Option.bind_some]
            have hsub : n - e₀ = (n - e₀ - 1) + 1 := by omega
            rw [hsub, List.replicate_succ, Fr1TASS.step?_cons_write hd, ← List.replicate_succ',
              List.replicate_succ]

private theorem unaryTrace_erased_step {Q : Type*} (A : Fr1TASS Unit Unit Q) (t : ℕ)
    (q₁ : Q) (e₁ m₁ : ℕ) (h : unaryTrace A (t + 1) = some (q₁, e₁, m₁)) :
    ∃ q₀ e₀ m₀, unaryTrace A t = some (q₀, e₀, m₀) ∧
      (e₁ = e₀ ∨ (e₁ = e₀ + 1 ∧ m₁ = e₁)) := by
  simp only [unaryTrace] at h
  cases ht : unaryTrace A t with
  | none => simp [ht] at h
  | some triple =>
    rcases triple with ⟨q₀, e₀, m₀⟩
    obtain ⟨_, hge⟩ := unaryTrace_bounds A t q₀ e₀ m₀ ht
    rw [ht] at h
    dsimp only at h
    cases hd : A.delta q₀ () with
    | none => simp [hd] at h
    | some res =>
      rcases res with ⟨q', opt⟩
      rw [hd] at h
      cases opt with
      | none =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨q₀, e₀, m₀, rfl, Or.inr ⟨rfl, max_eq_right hge⟩⟩
      | some u =>
        cases u
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨q₀, e₀, m₀, rfl, Or.inl rfl⟩

private theorem unaryTrace_erased_downward {Q : Type*} (A : Fr1TASS Unit Unit Q) :
    ∀ t q e m, unaryTrace A t = some (q, e, m) →
      ∀ k ≤ e, ∃ t' q' m', unaryTrace A t' = some (q', k, m') ∧ m' = k := by
  intro t
  induction t with
  | zero =>
    intro q e m h k hk
    simp only [unaryTrace, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    exact ⟨0, A.start, 0, rfl, rfl⟩
  | succ t ih =>
    intro q e m h k hk
    obtain ⟨q₀, e₀, m₀, ht, hstep⟩ := unaryTrace_erased_step A t q e m h
    rcases hstep with rfl | ⟨rfl, hm⟩
    · exact ih q₀ e m₀ ht k hk
    · by_cases hke : k ≤ e₀
      · exact ih q₀ e₀ m₀ ht k hke
      · have hkeq : k = e₀ + 1 := by omega
        subst hkeq
        exact ⟨t + 1, q, m, h, hm⟩

/-- **Lemma (ET half, `main.tex:664-669`)**: Every unary no-auxiliary-symbol Fr1TASS in ET mode
accepts either a finite prefix `{a^n | n ≤ E}` or all of `a^*` (`⊤`). -/
theorem lemma_unary_noAux_ET {Q : Type*} (A : Fr1TASS Unit Unit Q) :
    (∃ E : ℕ, A.langET = {w : List Unit | w.length ≤ E}) ∨ A.langET = ⊤ := by
  classical
  let reached (n : ℕ) : Prop := ∃ t q m, unaryTrace A t = some (q, n, m)
  have hmem_iff : ∀ w : List Unit, w ∈ A.langET ↔ reached w.length := by
    intro w
    rw [list_unit_eq_replicate w, Fr1TASS.mem_langET, Fr1TASS.acceptsET_iff, List.length_replicate]
    constructor
    · rintro ⟨qf, hsteps⟩
      obtain ⟨t, ht⟩ := Fr1TASS.exists_run_of_steps hsteps
      obtain ⟨q, e, m, htr, hm, hc⟩ := (unaryTrace_run_iff A w.length t ⟨qf, []⟩).mp ht
      have hlen : w.length - e = 0 := by
        have hrep := congrArg (List.length ∘ Fr1TASS.Config.tape) hc
        simpa using hrep.symm
      obtain ⟨hle, _⟩ := unaryTrace_bounds A t q e m htr
      have heq : e = w.length := by omega
      subst heq
      exact ⟨t, q, m, htr⟩
    · rintro ⟨t, q, m, htr⟩
      obtain ⟨t', q', m', htr', hm'⟩ := unaryTrace_erased_downward A t q w.length m htr w.length
        le_rfl
      have hrun : A.run t' (A.initial (List.replicate w.length ())) = some ⟨q', []⟩ := by
        have := (unaryTrace_run_iff A w.length t' ⟨q', List.replicate (w.length - w.length) ()⟩).mpr
          ⟨q', w.length, m', htr', by omega, rfl⟩
        simpa using this
      exact ⟨q', Fr1TASS.steps_of_run hrun⟩
  by_cases hall : ∀ n, reached n
  · right
    refine Language.ext fun w => ?_
    rw [hmem_iff]
    exact ⟨fun _ => trivial, fun _ => hall w.length⟩
  · left
    push Not at hall
    let N := Nat.find hall
    have hN : ¬ reached N := Nat.find_spec hall
    have h0 : reached 0 := ⟨0, A.start, 0, rfl⟩
    have hNpos : 1 ≤ N := by
      by_contra hlt
      have hN0 : N = 0 := by omega
      exact hN (hN0 ▸ h0)
    refine ⟨N - 1, Language.ext fun w => ?_⟩
    rw [hmem_iff]
    change reached w.length ↔ w.length ≤ N - 1
    constructor
    · intro hreach
      by_contra hgt
      have hle : N ≤ w.length := by omega
      obtain ⟨t, q, m, htr⟩ := hreach
      obtain ⟨t', q', m', htr', _⟩ := unaryTrace_erased_downward A t q w.length m htr N hle
      exact hN ⟨t', q', m', htr'⟩
    · intro hle
      have hlt : w.length < N := by omega
      by_contra hnot
      exact Nat.find_min hall hlt hnot

/-- Counterexample 1 to the literal AS-mode claim in `main.tex:665`: a 1-state unary no-aux
Fr1TASS with empty accepting set accepts `∅`, which is not `{a^n | n ≥ k}` for any `k`. -/
def unaryEmptyFr1TASS : Fr1TASS Unit Unit Unit where
  ord := inferInstance
  embed := Function.Embedding.refl Unit
  start := ()
  accept := ∅
  delta _ _ := none
  freezing := by intro _ _ _ _ h; cases h
  acceptEmpty := false

theorem lemma_unary_noAux_AS_counterexample_empty :
    unaryEmptyFr1TASS.NoAux ∧ unaryEmptyFr1TASS.langAS = 0 ∧
      ∀ k : ℕ, unaryEmptyFr1TASS.langAS ≠ {w : List Unit | k ≤ w.length} := by
  refine ⟨Fr1TASS.noAux_iff.mpr Function.surjective_id, ?_, ?_⟩
  · refine Language.ext fun w => ?_
    rw [Fr1TASS.mem_langAS, Fr1TASS.acceptsAS_iff]
    change (w = [] ∧ false = true) ∨ (∃ qf ∈ (∅ : Set Unit), _) ↔ False
    simp
  · intro k heq
    have hmem : List.replicate k () ∈ unaryEmptyFr1TASS.langAS := by
      rw [heq]
      change k ≤ (List.replicate k ()).length
      simp
    rw [Fr1TASS.mem_langAS, Fr1TASS.acceptsAS_iff] at hmem
    rcases hmem with ⟨_, h⟩ | ⟨_, h, _⟩
    · exact nomatch h
    · exact h

/-- Counterexample 2 to the literal AS-mode claim in `main.tex:665`: using the empty-word flag
(`main.tex:109`), a 3-state unary no-aux Fr1TASS accepts `{[]} ∪ {a^n | n ≥ 2}`, which is not
of the form `{a^n | n ≥ k}` for any `k`. -/
def unaryGapFr1TASS : Fr1TASS Unit Unit (Fin 3) where
  ord := inferInstance
  embed := Function.Embedding.refl Unit
  start := 0
  accept := {2}
  delta q _ :=
    match q with
    | 0 => some (1, none)
    | 1 => some (2, none)
    | 2 => none
  freezing := by intro q _ _ _ h; fin_cases q <;> cases h
  acceptEmpty := true

theorem lemma_unary_noAux_AS_counterexample_empty_flag :
    unaryGapFr1TASS.NoAux ∧
      [] ∈ unaryGapFr1TASS.langAS ∧
      [()] ∉ unaryGapFr1TASS.langAS ∧
      [(), ()] ∈ unaryGapFr1TASS.langAS ∧
      ∀ k : ℕ, unaryGapFr1TASS.langAS ≠ {w : List Unit | k ≤ w.length} := by
  have h0 : [] ∈ unaryGapFr1TASS.langAS := by
    rw [Fr1TASS.mem_langAS, Fr1TASS.acceptsAS_nil_iff]
    exact Or.inl rfl
  have h1 : [()] ∉ unaryGapFr1TASS.langAS := by
    rw [Fr1TASS.mem_langAS, Fr1TASS.acceptsAS_of_ne_nil (by simp)]
    rintro ⟨qf, hqf, v, hsteps⟩
    have hqf2 : qf = 2 := Set.mem_singleton_iff.mp hqf
    subst hqf2
    rcases Relation.ReflTransGen.cases_head hsteps with heq | ⟨c₁, hs1, hr1⟩
    · have hq := congrArg Fr1TASS.Config.state heq
      rw [Fr1TASS.initial_state] at hq; dsimp only [unaryGapFr1TASS] at hq
      exact absurd hq (by decide)
    · have hst1 : unaryGapFr1TASS.Step (unaryGapFr1TASS.initial [()]) ⟨1, []⟩ :=
        Fr1TASS.step_of_erase rfl
      have hc₁ := Fr1TASS.step_deterministic hs1 hst1
      subst hc₁
      change unaryGapFr1TASS.Steps ⟨1, []⟩ ⟨2, v⟩ at hr1
      rw [Fr1TASS.steps_nil_iff] at hr1
      exact absurd (congrArg Fr1TASS.Config.state hr1) (by intro h; cases h)
  have h2 : [(), ()] ∈ unaryGapFr1TASS.langAS := by
    rw [Fr1TASS.mem_langAS, Fr1TASS.acceptsAS_of_ne_nil (by simp)]
    have hs1 : unaryGapFr1TASS.Step (unaryGapFr1TASS.initial [(), ()]) ⟨1, [()]⟩ :=
      Fr1TASS.step_of_erase rfl
    have hs2 : unaryGapFr1TASS.Step ⟨1, [()]⟩ ⟨2, []⟩ :=
      Fr1TASS.step_of_erase rfl
    exact ⟨2, Set.mem_singleton _, [], Relation.ReflTransGen.head hs1
      (Relation.ReflTransGen.single hs2)⟩
  refine ⟨Fr1TASS.noAux_iff.mpr Function.surjective_id, h0, h1, h2, ?_⟩
  intro k heq
  rw [heq] at h0 h1
  change k ≤ 0 at h0
  change ¬ (k ≤ 1) at h1
  omega

/-- Unary tail language `{a^n | n ≥ k}` as a `Language Unit`. -/
@[expose] def unaryTailLang (k : ℕ) : Language Unit :=
  {w : List Unit | k ≤ w.length}

theorem mem_unaryTailLang_iff (k : ℕ) (w : List Unit) :
    w ∈ unaryTailLang k ↔ k ≤ w.length := Iff.rfl

/-- **Lemma (AS half, sharp repair of `main.tex:664-669`)**: Every unary no-auxiliary-symbol
Fr1TASS in AS mode accepts one of `0` (`∅`), `1` (`{[]}`), `{a^n | n ≥ k}`, or
`1 + {a^n | n ≥ k}` (the last case occurring only when `acceptEmpty = true`). In particular,
when `acceptEmpty = false`, its language is either `0` or `{a^n | n ≥ k}` for some `k : ℕ`. -/
theorem lemma_unary_noAux_AS {Q : Type*} (A : Fr1TASS Unit Unit Q) :
    A.langAS = 0 ∨ A.langAS = 1 ∨
      (∃ k : ℕ, A.langAS = unaryTailLang k) ∨
      (∃ k : ℕ, A.langAS = (1 : Language Unit) + unaryTailLang k) := by
  classical
  let hit (m : ℕ) : Prop := ∃ t q e, unaryTrace A t = some (q, e, m) ∧ q ∈ A.accept
  have hpos : ∀ w : List Unit, w ≠ [] → (w ∈ A.langAS ↔ ∃ m ≤ w.length, hit m) := by
    intro w hw
    rw [Fr1TASS.mem_langAS, Fr1TASS.acceptsAS_of_ne_nil hw,
      show A.initial w = A.initial (List.replicate w.length ()) from
        congrArg A.initial (list_unit_eq_replicate w)]
    constructor
    · rintro ⟨qf, hqf, v, hsteps⟩
      obtain ⟨t, ht⟩ := Fr1TASS.exists_run_of_steps hsteps
      obtain ⟨q, e, m, htr, hm, hc⟩ := (unaryTrace_run_iff A w.length t ⟨qf, v⟩).mp ht
      have hqq : qf = q := congrArg Fr1TASS.Config.state hc
      subst hqq
      exact ⟨m, hm, t, qf, e, htr, hqf⟩
    · rintro ⟨m, hm, t, q, e, htr, hq⟩
      have hrun := (unaryTrace_run_iff A w.length t ⟨q, List.replicate (w.length - e) ()⟩).mpr
        ⟨q, e, m, htr, hm, rfl⟩
      exact ⟨q, hq, List.replicate (w.length - e) (), Fr1TASS.steps_of_run hrun⟩
  by_cases hhit : ∃ m, hit m
  · let k₀ := Nat.find hhit
    have hk₀ : hit k₀ := Nat.find_spec hhit
    by_cases hnil : [] ∈ A.langAS
    · by_cases hk0 : k₀ = 0
      · right; right; left
        refine ⟨0, Language.ext fun w => ?_⟩
        change w ∈ A.langAS ↔ 0 ≤ w.length
        simp only [Nat.zero_le, iff_true]
        by_cases hw : w = []
        · subst hw; exact hnil
        · exact (hpos w hw).mpr ⟨0, Nat.zero_le _, hk0 ▸ hk₀⟩
      · right; right; right
        refine ⟨k₀, Language.ext fun w => ?_⟩
        change w ∈ A.langAS ↔ w = [] ∨ k₀ ≤ w.length
        by_cases hw : w = []
        · subst hw; exact ⟨fun _ => Or.inl rfl, fun _ => hnil⟩
        · rw [hpos w hw]
          constructor
          · rintro ⟨m, hm, hmh⟩
            exact Or.inr (le_trans (Nat.find_min' hhit hmh) hm)
          · rintro (h | hle)
            · exact absurd h hw
            · exact ⟨k₀, hle, hk₀⟩
    · right; right; left
      have hkpos : 1 ≤ k₀ := by
        by_contra hlt
        have hk0 : k₀ = 0 := by omega
        obtain ⟨t, q, e, htr, hq⟩ := hk0 ▸ hk₀
        have ht0 : t = 0 := by
          cases t with
          | zero => rfl
          | succ t' =>
            simp only [unaryTrace] at htr
            cases ht' : unaryTrace A t' with
            | none => simp [ht'] at htr
            | some tr =>
              rcases tr with ⟨q₀, e₀, m₀⟩
              rw [ht'] at htr
              dsimp only at htr
              cases hd : A.delta q₀ () with
              | none => simp [hd] at htr
              | some res =>
                rcases res with ⟨q₁, opt⟩
                rw [hd] at htr
                cases opt with
                | none =>
                  simp only [Option.some.injEq, Prod.mk.injEq] at htr
                  omega
                | some u =>
                  cases u
                  simp only [Option.some.injEq, Prod.mk.injEq] at htr
                  omega
        subst ht0
        simp only [unaryTrace, Option.some.injEq, Prod.mk.injEq] at htr
        rcases htr with ⟨rfl, _, _⟩
        exact hnil (by rw [Fr1TASS.mem_langAS, Fr1TASS.acceptsAS_nil_iff]; exact Or.inr hq)
      refine ⟨k₀, Language.ext fun w => ?_⟩
      change w ∈ A.langAS ↔ k₀ ≤ w.length
      by_cases hw : w = []
      · subst hw
        simp only [List.length_nil]
        exact ⟨fun h => absurd h hnil, fun h => by omega⟩
      · rw [hpos w hw]
        constructor
        · rintro ⟨m, hm, hmh⟩
          exact le_trans (Nat.find_min' hhit hmh) hm
        · intro hle
          exact ⟨k₀, hle, hk₀⟩
  · by_cases hnil : [] ∈ A.langAS
    · right; left
      refine Language.ext fun w => ?_
      change w ∈ A.langAS ↔ w = []
      by_cases hw : w = []
      · subst hw; exact ⟨fun _ => rfl, fun _ => hnil⟩
      · rw [hpos w hw]
        exact ⟨fun ⟨m, _, hm⟩ => absurd ⟨m, hm⟩ hhit, fun h => absurd h hw⟩
    · left
      refine Language.ext fun w => ?_
      change w ∈ A.langAS ↔ False
      by_cases hw : w = []
      · subst hw; exact ⟨hnil, False.elim⟩
      · rw [hpos w hw]
        exact ⟨fun ⟨m, _, hm⟩ => absurd ⟨m, hm⟩ hhit, False.elim⟩

private theorem list_map_refl_emb {α : Type*} (l : List α) :
    l.map (Function.Embedding.refl α) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => exact congrArg (x :: ·) ih

/-- **Incomparability (`main.tex:662-663`)**: Without auxiliary symbols, AS mode and ET mode
are incomparable even over the unary alphabet `Unit`:
1. `{w : List Unit | w.length ≤ 1}` is accepted in ET mode without auxiliary symbols, but by no
   unary no-aux Fr1TASS in AS mode.
2. `{w : List Unit | 1 ≤ w.length}` is accepted in AS mode without auxiliary symbols, but by no
   Fr1TASS in ET mode. -/
theorem corollary_noAux_AS_ET_incomparable :
    (∃ (Q : Type) (_ : Finite Q) (A : Fr1TASS Unit Unit Q),
        A.langET = {w : List Unit | w.length ≤ 1}) ∧
    (∀ (Q : Type*) (B : Fr1TASS Unit Unit Q), B.langAS ≠ {w : List Unit | w.length ≤ 1}) ∧
    (∃ (Q : Type) (_ : Finite Q) (A : Fr1TASS Unit Unit Q),
        A.langAS = {w : List Unit | 1 ≤ w.length}) ∧
    (∀ (Q : Type*) (B : Fr1TASS Unit Unit Q), B.langET ≠ {w : List Unit | 1 ≤ w.length}) := by
  let etLe1 : Fr1TASS Unit Unit Bool :=
    { ord := inferInstance
      embed := Function.Embedding.refl Unit
      start := false
      accept := ∅
      delta q _ := if q then none else some (true, none)
      freezing := by intro q _ _ _ h; cases q <;> cases h
      acceptEmpty := false }
  let asGe1 : Fr1TASS Unit Unit Bool :=
    { ord := inferInstance
      embed := Function.Embedding.refl Unit
      start := false
      accept := {true}
      delta q _ := if q then none else some (true, none)
      freezing := by intro q _ _ _ h; cases q <;> cases h
      acceptEmpty := false }
  refine ⟨⟨Bool, inferInstance, etLe1, ?_⟩, ?_, ⟨Bool, inferInstance, asGe1, ?_⟩, ?_⟩
  · refine Language.ext fun w => ?_
    rw [Fr1TASS.mem_langET, Fr1TASS.acceptsET_iff]
    change (∃ qf, etLe1.Steps (etLe1.initial w) ⟨qf, []⟩) ↔ w.length ≤ 1
    cases w with
    | nil =>
      exact ⟨fun _ => by simp, fun _ => ⟨false, Relation.ReflTransGen.refl⟩⟩
    | cons u rest =>
      cases u
      cases rest with
      | nil =>
        refine ⟨fun _ => by simp, fun _ => ⟨true, ?_⟩⟩
        exact Relation.ReflTransGen.single (Fr1TASS.step_of_erase rfl)
      | cons u' rest' =>
        cases u'
        simp only [List.length_cons, Nat.reduceLeDiff, iff_false, not_exists]
        intro qf hsteps
        rcases Relation.ReflTransGen.cases_head hsteps with heq | ⟨c₁, hs1, hr1⟩
        · exact List.cons_ne_nil _ _ (congrArg Fr1TASS.Config.tape heq)
        · have hinit : etLe1.initial (() :: () :: rest') = ⟨false, () :: () :: rest'⟩ := by
            simp only [Fr1TASS.initial_eq, etLe1, list_map_refl_emb]
          have h1 : etLe1.Step (etLe1.initial (() :: () :: rest')) ⟨true, () :: rest'⟩ := by
            rw [hinit]
            exact Fr1TASS.step_of_erase rfl
          have hc₁ := Fr1TASS.step_deterministic hs1 h1
          subst hc₁
          rcases Relation.ReflTransGen.cases_head hr1 with heq | ⟨c₂, hs2, _⟩
          · exact List.cons_ne_nil _ _ (congrArg Fr1TASS.Config.tape heq)
          · simp [Fr1TASS.step_iff, Fr1TASS.step?_cons, etLe1] at hs2
  · intro Q B heq
    have h0 : [] ∈ B.langAS := by rw [heq]; change 0 ≤ 1; omega
    have h1 : [()] ∈ B.langAS := by rw [heq]; change 1 ≤ 1; omega
    have h2 : [(), ()] ∉ B.langAS := by rw [heq]; change ¬ (2 ≤ 1); omega
    rcases lemma_unary_noAux_AS B with h | h | ⟨k, h⟩ | ⟨k, h⟩
    · rw [h] at h0; exact h0
    · rw [h] at h1; exact nomatch h1
    · rw [h] at h1 h2; change k ≤ 1 at h1; change ¬ (k ≤ 2) at h2; omega
    · rw [h] at h1 h2
      rcases h1 with hnil | hk1
      · exact nomatch hnil
      · change k ≤ 1 at hk1
        exact h2 (Or.inr (by change k ≤ 2; omega))
  · refine Language.ext fun w => ?_
    rw [Fr1TASS.mem_langAS]
    change asGe1.AcceptsAS w ↔ 1 ≤ w.length
    cases w with
    | nil =>
      rw [Fr1TASS.acceptsAS_nil_iff]
      simp [asGe1]
    | cons u rest =>
      cases u
      rw [Fr1TASS.acceptsAS_of_ne_nil (List.cons_ne_nil _ _)]
      refine ⟨fun _ => by simp, fun _ => ⟨true, Set.mem_singleton _, rest, ?_⟩⟩
      have hinit : asGe1.initial (() :: rest) = ⟨false, () :: rest⟩ := by
        simp only [Fr1TASS.initial_eq, asGe1, list_map_refl_emb]
      rw [hinit]
      exact Relation.ReflTransGen.single (Fr1TASS.step_of_erase rfl)
  · intro Q B heq
    have hnil : [] ∈ B.langET := Fr1TASS.nil_mem_langET B
    rw [heq] at hnil
    change 1 ≤ 0 at hnil
    omega

/-! ### Figure 4 (`fig:abnoaux`): `L_{ab}` in ET mode without auxiliary symbols -/

/-- The binary language `L_{ab} = {w ∈ {a, b}^* | |w|_b ≤ |w|_a ≤ |w|_b + 1}` (`main.tex:671`). -/
@[expose] def langAB : Language AB :=
  {w : List AB | w.count .b ≤ w.count .a ∧ w.count .a ≤ w.count .b + 1}

theorem mem_langAB_iff (w : List AB) :
    w ∈ langAB ↔ w.count .b ≤ w.count .a ∧ w.count .a ≤ w.count .b + 1 := Iff.rfl

@[instance_reducible]
private def abOrd : LinearOrder AB :=
  LinearOrder.lift' abEquivBool abEquivBool.injective

/-- The 2-state no-auxiliary-symbol Fr1TASS from Figure `fig:abnoaux` (`main.tex:673-700`).
State `false` corresponds to state `1` (expecting `a` to erase while skipping `b`) and state
`true` corresponds to state `2` (expecting `b` to erase while skipping `a`). -/
def abNoAuxETFr1TASS : Fr1TASS AB AB Bool where
  ord := abOrd
  embed := Function.Embedding.refl AB
  start := false
  accept := ∅
  delta q x :=
    match q, x with
    | false, .a => some (true, none)
    | false, .b => some (false, some .b)
    | true, .b => some (false, none)
    | true, .a => some (true, some .a)
  freezing := by
    let : LinearOrder AB := abOrd
    intro q x q' y h
    cases q <;> cases x <;> cases h <;> exact le_rfl
  acceptEmpty := false

private def abDiff (q : Bool) (u : List AB) : ℤ :=
  (u.count .a : ℤ) - (u.count .b : ℤ) + if q then 1 else 0

private theorem abNoAuxET_step_diff {c₁ c₂ : Fr1TASS.Config Bool AB}
    (h : abNoAuxETFr1TASS.Step c₁ c₂) :
    abDiff c₂.state c₂.tape = abDiff c₁.state c₁.tape := by
  rcases c₁ with ⟨q, u⟩
  cases u with
  | nil => simp [Fr1TASS.step_iff, Fr1TASS.step?_nil] at h
  | cons x rest =>
    cases q <;> cases x <;>
      simp only [Fr1TASS.step_iff, Fr1TASS.step?_cons, abNoAuxETFr1TASS, Option.some.injEq] at h <;>
      subst h <;>
      simp [abDiff, List.count_append] <;>
      omega

private theorem abNoAuxET_steps_diff {c₁ c₂ : Fr1TASS.Config Bool AB}
    (h : abNoAuxETFr1TASS.Steps c₁ c₂) :
    abDiff c₂.state c₂.tape = abDiff c₁.state c₁.tape := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact (abNoAuxET_step_diff hstep).trans ih

private theorem abNoAuxET_skip_b (k : ℕ) (tail : List AB) :
    abNoAuxETFr1TASS.Steps ⟨false, List.replicate k .b ++ tail⟩
      ⟨false, tail ++ List.replicate k .b⟩ := by
  induction k generalizing tail with
  | zero => simpa using Relation.ReflTransGen.refl
  | succ k ih =>
    have h1 : abNoAuxETFr1TASS.Step ⟨false, .b :: (List.replicate k .b ++ tail)⟩
        ⟨false, (List.replicate k .b ++ tail) ++ [.b]⟩ :=
      Fr1TASS.step_of_write rfl
    rw [List.append_assoc] at h1
    have h2 := ih (tail ++ [.b])
    simpa [List.replicate_succ, List.replicate_succ', List.cons_append, List.append_assoc] using
      Relation.ReflTransGen.head h1 h2

private theorem abNoAuxET_skip_a (k : ℕ) (tail : List AB) :
    abNoAuxETFr1TASS.Steps ⟨true, List.replicate k .a ++ tail⟩
      ⟨true, tail ++ List.replicate k .a⟩ := by
  induction k generalizing tail with
  | zero => simpa using Relation.ReflTransGen.refl
  | succ k ih =>
    have h1 : abNoAuxETFr1TASS.Step ⟨true, .a :: (List.replicate k .a ++ tail)⟩
        ⟨true, (List.replicate k .a ++ tail) ++ [.a]⟩ :=
      Fr1TASS.step_of_write rfl
    rw [List.append_assoc] at h1
    have h2 := ih (tail ++ [.a])
    simpa [List.replicate_succ, List.replicate_succ', List.cons_append, List.append_assoc] using
      Relation.ReflTransGen.head h1 h2

private theorem split_first_a (u : List AB) (ha : 0 < u.count .a) :
    ∃ k r, u = List.replicate k .b ++ .a :: r := by
  induction u with
  | nil => simp at ha
  | cons x rest ih =>
    cases x with
    | a => exact ⟨0, rest, rfl⟩
    | b =>
      have ha' : 0 < rest.count .a := by simpa [List.count_cons] using ha
      obtain ⟨k, r, rfl⟩ := ih ha'
      exact ⟨k + 1, r, by simp [List.replicate_succ]⟩

private theorem split_first_b (u : List AB) (hb : 0 < u.count .b) :
    ∃ k r, u = List.replicate k .a ++ .b :: r := by
  induction u with
  | nil => simp at hb
  | cons x rest ih =>
    cases x with
    | b => exact ⟨0, rest, rfl⟩
    | a =>
      have hb' : 0 < rest.count .b := by simpa [List.count_cons] using hb
      obtain ⟨k, r, rfl⟩ := ih hb'
      exact ⟨k + 1, r, by simp [List.replicate_succ]⟩

private theorem ab_count_add (u : List AB) : u.count .a + u.count .b = u.length := by
  induction u with
  | nil => rfl
  | cons x rest ih =>
    cases x <;> simp <;> omega

private theorem abNoAuxET_complete :
    ∀ n (q : Bool) (u : List AB), u.length = n →
      (abDiff q u = 0 ∨ abDiff q u = 1) →
      ∃ qf, abNoAuxETFr1TASS.Steps ⟨q, u⟩ ⟨qf, []⟩ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro q u hn hdiff
    cases u with
    | nil => exact ⟨q, Relation.ReflTransGen.refl⟩
    | cons x rest =>
      have hlen_pos : 0 < (x :: rest).length := by simp
      have hsum := ab_count_add (x :: rest)
      cases q with
      | false =>
        have ha : 0 < (x :: rest).count .a := by
          simp only [abDiff, Bool.false_eq_true, ↓reduceIte, add_zero] at hdiff
          omega
        obtain ⟨k, r, hsplit⟩ := split_first_a (x :: rest) ha
        have hs1 := abNoAuxET_skip_b k (.a :: r)
        have hs2 : abNoAuxETFr1TASS.Step ⟨false, .a :: (r ++ List.replicate k .b)⟩
            ⟨true, r ++ List.replicate k .b⟩ :=
          Fr1TASS.step_of_erase rfl
        have hstep : abNoAuxETFr1TASS.Steps ⟨false, x :: rest⟩
            ⟨true, r ++ List.replicate k .b⟩ := by
          rw [hsplit]
          exact hs1.tail (by simpa [List.cons_append] using hs2)
        have hlen' : (r ++ List.replicate k AB.b).length < n := by
          have := congrArg List.length hsplit
          simp only [List.length_append, List.length_replicate, List.length_cons] at this
          rw [← hn]
          simp only [List.length_append, List.length_replicate, List.length_cons]
          omega
        have hdiff' : abDiff true (r ++ List.replicate k .b) = 0 ∨
            abDiff true (r ++ List.replicate k .b) = 1 := by
          rw [abNoAuxET_steps_diff hstep]
          exact hdiff
        obtain ⟨qf, hrest⟩ := ih _ hlen' true (r ++ List.replicate k .b) rfl hdiff'
        exact ⟨qf, hstep.trans hrest⟩
      | true =>
        have hb : 0 < (x :: rest).count .b := by
          simp only [abDiff, ↓reduceIte] at hdiff
          omega
        obtain ⟨k, r, hsplit⟩ := split_first_b (x :: rest) hb
        have hs1 := abNoAuxET_skip_a k (.b :: r)
        have hs2 : abNoAuxETFr1TASS.Step ⟨true, .b :: (r ++ List.replicate k .a)⟩
            ⟨false, r ++ List.replicate k .a⟩ :=
          Fr1TASS.step_of_erase rfl
        have hstep : abNoAuxETFr1TASS.Steps ⟨true, x :: rest⟩
            ⟨false, r ++ List.replicate k .a⟩ := by
          rw [hsplit]
          exact hs1.tail (by simpa [List.cons_append] using hs2)
        have hlen' : (r ++ List.replicate k AB.a).length < n := by
          have := congrArg List.length hsplit
          simp only [List.length_append, List.length_replicate, List.length_cons] at this
          rw [← hn]
          simp only [List.length_append, List.length_replicate, List.length_cons]
          omega
        have hdiff' : abDiff false (r ++ List.replicate k .a) = 0 ∨
            abDiff false (r ++ List.replicate k .a) = 1 := by
          rw [abNoAuxET_steps_diff hstep]
          exact hdiff
        obtain ⟨qf, hrest⟩ := ih _ hlen' false (r ++ List.replicate k .a) rfl hdiff'
        exact ⟨qf, hstep.trans hrest⟩

/-- **Figure `fig:abnoaux` (`main.tex:671-700`)**: `abNoAuxETFr1TASS` has no auxiliary symbols and
accepts `langAB` in empty-tape (ET) mode. -/
theorem abNoAuxETFr1TASS_langET :
    abNoAuxETFr1TASS.NoAux ∧ abNoAuxETFr1TASS.langET = langAB := by
  refine ⟨Fr1TASS.noAux_iff.mpr Function.surjective_id, Language.ext fun w => ?_⟩
  rw [Fr1TASS.mem_langET, Fr1TASS.acceptsET_iff]
  change (∃ qf, abNoAuxETFr1TASS.Steps (abNoAuxETFr1TASS.initial w) ⟨qf, []⟩) ↔
    w.count .b ≤ w.count .a ∧ w.count .a ≤ w.count .b + 1
  have hinit : abNoAuxETFr1TASS.initial w = ⟨false, w⟩ := by
    simp only [Fr1TASS.initial_eq, abNoAuxETFr1TASS, list_map_refl_emb]
  rw [hinit]
  constructor
  · rintro ⟨qf, hsteps⟩
    have hd := abNoAuxET_steps_diff hsteps
    cases qf <;> simp [abDiff] at hd <;> omega
  · rintro ⟨h1, h2⟩
    have hdiff : abDiff false w = 0 ∨ abDiff false w = 1 := by
      simp only [abDiff, Bool.false_eq_true, ↓reduceIte, add_zero]
      omega
    exact abNoAuxET_complete w.length false w rfl hdiff

/-! ### Computation flattening (`fig:flattening`) and AS-mode impossibilities -/

/-- **Computation flattening (`fig:flattening`, `main.tex:702-717`)**: Any `m`-step run of a
no-auxiliary-symbol Fr1TASS can be flattened into an input word `w'` (the lifted head symbols read
in the `m` steps) such that on `w' ++ tail` the system reaches the exact same final state in `m`
steps for every trailing tape `tail`. -/
theorem noAux_flatten_run {α Γ Q : Type*} (A : Fr1TASS α Γ Q) (hno : A.NoAux) :
    ∀ m (q₀ qf : Q) (u v : List Γ),
      A.run m ⟨q₀, u⟩ = some ⟨qf, v⟩ →
      ∃ (w' : List α) (out : List Γ),
        ∀ tail : List Γ,
          A.run m ⟨q₀, w'.map A.embed ++ tail⟩ = some ⟨qf, tail ++ out⟩ := by
  have hsurj : Function.Surjective A.embed := Fr1TASS.noAux_iff.mp hno
  intro m
  induction m with
  | zero =>
    intro q₀ qf u v h
    simp only [Fr1TASS.run_zero, Option.some.injEq] at h
    have hq : q₀ = qf := congrArg Fr1TASS.Config.state h
    subst hq
    exact ⟨[], [], fun tail => by simp⟩
  | succ m ih =>
    intro q₀ qf u v h
    rw [Fr1TASS.run_succ] at h
    cases u with
    | nil => simp [Fr1TASS.step?_nil] at h
    | cons c rest =>
      cases hd : A.delta q₀ c with
      | none => simp [Fr1TASS.step?_cons, hd] at h
      | some res =>
        rcases res with ⟨q₁, opt⟩
        let a : α := Function.surjInv hsurj c
        have ha : A.embed a = c := Function.surjInv_eq hsurj c
        cases opt with
        | none =>
          rw [Fr1TASS.step?_cons_erase hd, Option.bind_some] at h
          obtain ⟨w₁, out₁, hw₁⟩ := ih q₁ qf rest v h
          refine ⟨a :: w₁, out₁, fun tail => ?_⟩
          rw [List.map_cons, List.cons_append, ha, Fr1TASS.run_succ,
            Fr1TASS.step?_cons_erase hd, Option.bind_some]
          exact hw₁ tail
        | some b =>
          rw [Fr1TASS.step?_cons_write hd, Option.bind_some] at h
          obtain ⟨w₁, out₁, hw₁⟩ := ih q₁ qf (rest ++ [b]) v h
          refine ⟨a :: w₁, b :: out₁, fun tail => ?_⟩
          rw [List.map_cons, List.cons_append, ha, Fr1TASS.run_succ,
            Fr1TASS.step?_cons_write hd, Option.bind_some]
          simpa [List.append_assoc] using hw₁ (tail ++ [b])

/-- Right-ideal consequence of computation flattening: if a no-aux Fr1TASS accepts any nonempty
word in AS mode, then there exists a word `w'` such that `w' ++ z` is accepted for every `z`. -/
theorem noAux_acceptsAS_right_ideal {α Γ Q : Type*} (A : Fr1TASS α Γ Q) (hno : A.NoAux)
    {w : List α} (hw : w ≠ []) (hmem : w ∈ A.langAS) :
    ∃ w' : List α, ∀ z : List α, w' ++ z ∈ A.langAS := by
  rw [Fr1TASS.mem_langAS, Fr1TASS.acceptsAS_of_ne_nil hw] at hmem
  obtain ⟨qf, hqf, v, hsteps⟩ := hmem
  obtain ⟨m, hm⟩ := Fr1TASS.exists_run_of_steps hsteps
  obtain ⟨w', out, hw'⟩ := noAux_flatten_run A hno m A.start qf (w.map A.embed) v hm
  refine ⟨w', fun z => ?_⟩
  rw [Fr1TASS.mem_langAS]
  by_cases hnil : w' ++ z = []
  · rw [hnil, Fr1TASS.acceptsAS_nil_iff]
    have hrun := hw' (z.map A.embed)
    have hboth : w'.map A.embed ++ z.map A.embed = [] := by
      rw [← List.map_append, hnil, List.map_nil]
    rw [hboth] at hrun
    cases m with
    | zero =>
      simp only [Fr1TASS.run_zero, Option.some.injEq] at hrun
      have hq : A.start = qf := congrArg Fr1TASS.Config.state hrun
      exact Or.inr (hq ▸ hqf)
    | succ m' =>
      simp [Fr1TASS.run_succ, Fr1TASS.step?_nil] at hrun
  · rw [Fr1TASS.acceptsAS_of_ne_nil hnil]
    refine ⟨qf, hqf, z.map A.embed ++ out, Fr1TASS.steps_of_run (n := m) ?_⟩
    simpa [Fr1TASS.initial_eq, List.map_append] using hw' (z.map A.embed)

/-- **Lemma (`main.tex:709-717`)**: No Fr1TASS without auxiliary symbols accepts `langAB` in AS
mode. -/
theorem lemma_noAux_not_langAB {Γ Q : Type*} (A : Fr1TASS AB Γ Q) (hno : A.NoAux) :
    A.langAS ≠ langAB := by
  intro heq
  have ha : [AB.a] ∈ A.langAS := by
    rw [heq]
    change ([AB.a]).count AB.b ≤ ([AB.a]).count AB.a ∧
      ([AB.a]).count AB.a ≤ ([AB.a]).count AB.b + 1
    decide
  obtain ⟨w', hw'⟩ := noAux_acceptsAS_right_ideal A hno (List.cons_ne_nil _ _) ha
  have h1 := hw' []
  have h2 := hw' [AB.a, AB.a]
  rw [heq] at h1 h2
  change (w' ++ []).count AB.b ≤ (w' ++ []).count AB.a ∧
    (w' ++ []).count AB.a ≤ (w' ++ []).count AB.b + 1 at h1
  change (w' ++ [AB.a, AB.a]).count AB.b ≤ (w' ++ [AB.a, AB.a]).count AB.a ∧
    (w' ++ [AB.a, AB.a]).count AB.a ≤ (w' ++ [AB.a, AB.a]).count AB.b + 1 at h2
  simp [List.count_append] at h1 h2
  omega

/-- Specialization of `lemma_noAux_not_langAB` to `A : Fr1TASS AB AB Q`. -/
theorem lemma_noAux_not_langAB_same_alphabet {Q : Type*} (A : Fr1TASS AB AB Q) :
    A.langAS ≠ langAB :=
  lemma_noAux_not_langAB A (Fr1TASS.noAux_of_finite A)

/-! ### Language of palindromes (`main.tex:719-730`) -/

/-- The language of binary palindromes `L_{pal} = {w ∈ {a, b}^* | w = w^R}` (`main.tex:722`). -/
@[expose] def langPal : Language AB :=
  {w : List AB | w = w.reverse}

theorem mem_langPal_iff (w : List AB) : w ∈ langPal ↔ w = w.reverse := Iff.rfl

/-- **Theorem (`main.tex:724-730`)**: Under Section 6's standing no-auxiliary-symbols hypothesis
(`Σ = Γ`, `main.tex:661, 722`), no no-auxiliary-symbol Fr1TASS accepts the binary palindrome
language `langPal` in AS mode. (Whether a general Fr1TASS with auxiliary symbols can accept
`langPal` is explicitly stated as open at `main.tex:720, 736`.) -/
theorem theorem_noAux_not_langPal {Γ Q : Type*} (A : Fr1TASS AB Γ Q) (hno : A.NoAux) :
    A.langAS ≠ langPal := by
  intro heq
  have ha : [AB.a] ∈ A.langAS := by
    rw [heq]
    change ([AB.a] : List AB) = ([AB.a] : List AB).reverse
    rfl
  obtain ⟨w', hw'⟩ := noAux_acceptsAS_right_ideal A hno (List.cons_ne_nil _ _) ha
  cases w' with
  | nil =>
    have hab := hw' [AB.a, AB.b]
    rw [heq] at hab
    change [AB.a, AB.b] = ([AB.a, AB.b]).reverse at hab
    exact absurd hab (by decide)
  | cons c rest =>
    have hca := hw' [AB.a]
    have hcb := hw' [AB.b]
    rw [heq] at hca hcb
    change (c :: rest) ++ [AB.a] = ((c :: rest) ++ [AB.a]).reverse at hca
    change (c :: rest) ++ [AB.b] = ((c :: rest) ++ [AB.b]).reverse at hcb
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.cons_append] at hca hcb
    have h1 : c = AB.a := (List.cons.inj hca).1
    have h2 : c = AB.b := (List.cons.inj hcb).1
    exact absurd (h1.symm.trans h2) (by decide)

/-- Specialization of `theorem_noAux_not_langPal` to `A : Fr1TASS AB AB Q`. -/
theorem theorem_noAux_not_langPal_same_alphabet {Q : Type*} (A : Fr1TASS AB AB Q) :
    A.langAS ≠ langPal :=
  theorem_noAux_not_langPal A (Fr1TASS.noAux_of_finite A)

end Papers.arxiv_2309_02753
