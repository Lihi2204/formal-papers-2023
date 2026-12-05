module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Pighizzini, Luca Prigioniero,
   "Once-Marking and Always-Marking 1-Limited Automata", arXiv:2309.02763,
   https://arxiv.org/abs/2309.02763, DOI: https://doi.org/10.4204/EPTCS.386.17. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.DFA
public import Mathlib.Computability.NFA
public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2309_02763.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Papers.arxiv_2309_02763.LowerBounds
import Papers.arxiv_2309_02763.TransitionTables

/-!
# Deterministic Transition-Table Simulations and Theorem 8 (`th:upperDetAM`)

This module formalizes the deterministic transition-table conversion of deterministic `1`-limited
automata (Pighizzini–Pisoni 2014, Theorem 2) and proves Theorem 8 (`th:upperDetAM`,
`main.tex:1126-1128`) of Giovanni Pighizzini and Luca Prigioniero, *"Once-Marking and
Always-Marking 1-Limited Automata"* (`arXiv:2309.02763`), together with a `1`-state binary-alphabet
sharpness witness distinguishing partial `1DFA`s (`n · (n + 1)^n` states) from complete `1DFA`s
(`n · (n + 1)^n + 1` states).

## Main definitions and results

- `detOneLAToPartialDFA`, `accepts_detOneLAToPartialDFA`,
  `det_oneLA_to_partialDFA_and_nfa_bound`: every `n`-state deterministic `1-LA` is simulated by a
  partial `1DFA` and by a `1NFA` with `n · (n + 1)^n` states.
- `dam_to_partialDFA_and_nfa_bound`: **Theorem 8 (`th:upperDetAM`)** — every `n`-state `D-AM-1-LA`
  is simulated by a partial `1DFA` and by a `1NFA` with `n · (n + 1)^n` states, and by a complete
  `1DFA` with `n · (n + 1)^n + 1` states.
- `completeDFASharpnessM`, `complete_dfa_sharpness_n1`: a `1`-state binary-alphabet `D-AM-1-LA`
  whose language requires at least `3 > 1 · (1 + 1)^1` states on any complete Mathlib `DFA`.
-/

public section

namespace Papers.arxiv_2309_02763

section DeterministicUpper

variable {Q α Γ : Type*}

/-- Graph relation `{(p, q) | f p = some q}` of a partial function `f : Q → Option Q`. -/
private def graphOf (f : Q → Option Q) : Set (Q × Q) :=
  { pq | f pq.1 = some pq.2 }

/-- A binary relation `τ ⊆ Q × Q` is functional (single-valued). -/
private def IsFunctional (τ : Set (Q × Q)) : Prop :=
  ∀ p q₁ q₂, (p, q₁) ∈ τ → (p, q₂) ∈ τ → q₁ = q₂

private lemma isFunctional_initTable {M : OneLimitedAutomaton Q α Γ} (hdet : M.IsDeterministic) :
    IsFunctional (initTable M) := by
  rw [OneLimitedAutomaton.isDeterministic_iff] at hdet
  intro p q₁ q₂ h1 h2
  rw [mem_initTable_iff] at h1 h2
  rcases h1 with ⟨γ₁, h₁⟩
  rcases h2 with ⟨γ₂, h₂⟩
  exact congrArg Prod.fst (hdet p .lend h₁ h₂)

private lemma isFunctional_nextTable {M : OneLimitedAutomaton Q α Γ} (hdet : M.IsDeterministic)
    {τ : Set (Q × Q)} (hτ : IsFunctional τ) (s : TapeSym Γ) :
    IsFunctional (nextTable M τ s) := by
  rw [OneLimitedAutomaton.isDeterministic_iff] at hdet
  let loop : Q → Q → Prop := fun q₁ q₂ =>
    ∃ p₁ γ', (p₁, γ', Dir.left) ∈ M.step q₁ s ∧ (p₁, q₂) ∈ τ
  have hloop_det : ∀ a b₁ b₂, loop a b₁ → loop a b₂ → b₁ = b₂ := by
    rintro a b₁ b₂ ⟨p₁, γ₁, h₁, ht₁⟩ ⟨p₂, γ₂, h₂, ht₂⟩
    have hp : p₁ = p₂ := congrArg Prod.fst (hdet a s h₁ h₂)
    subst hp
    exact hτ p₁ b₁ b₂ ht₁ ht₂
  have hdisj : ∀ a b r γ', loop a b → (r, γ', Dir.right) ∈ M.step a s → False := by
    rintro a b r γ' ⟨p₁, γ₁, h₁, _⟩ h₂
    have hd : Dir.left = Dir.right := congrArg (fun x => x.2.2) (hdet a s h₁ h₂)
    cases hd
  have hsame_end : ∀ a r₁ r₂,
      Relation.ReflTransGen loop a r₁ → Relation.ReflTransGen loop a r₂ →
      (∃ q₁ γ₁, (q₁, γ₁, Dir.right) ∈ M.step r₁ s) →
      (∃ q₂ γ₂, (q₂, γ₂, Dir.right) ∈ M.step r₂ s) →
      r₁ = r₂ := by
    intro a r₁ r₂ h₁ h₂ hr₁ hr₂
    induction h₁ using Relation.ReflTransGen.head_induction_on with
    | refl =>
      rcases Relation.ReflTransGen.cases_head h₂ with rfl | ⟨b, hab, _⟩
      · rfl
      · rcases hr₁ with ⟨q₁, γ₁, hq₁⟩
        exact False.elim (hdisj _ _ _ _ hab hq₁)
    | @head u v huv _ ih =>
      rcases Relation.ReflTransGen.cases_head h₂ with rfl | ⟨b, hub, hb2⟩
      · rcases hr₂ with ⟨q₂, γ₂, hq₂⟩
        exact False.elim (hdisj _ _ _ _ huv hq₂)
      · have hvb : v = b := hloop_det u v b huv hub
        subst hvb
        exact ih hb2
  intro p q₁ q₂ h1 h2
  rw [mem_nextTable_iff] at h1 h2
  rcases h1 with ⟨r₁, γ₁, h₁, htr₁⟩
  rcases h2 with ⟨r₂, γ₂, h₂, htr₂⟩
  have hr : r₁ = r₂ := hsame_end p r₁ r₂ h₁ h₂ ⟨q₁, γ₁, htr₁⟩ ⟨q₂, γ₂, htr₂⟩
  subst hr
  exact congrArg Prod.fst (hdet r₁ s htr₁ htr₂)

private noncomputable def tableToFun (τ : Set (Q × Q)) : Q → Option Q :=
  fun p =>
    match Classical.dec (∃ q, (p, q) ∈ τ) with
    | isTrue h => some (Classical.choose h)
    | isFalse _ => none

private lemma graphOf_tableToFun {τ : Set (Q × Q)} (hτ : IsFunctional τ) :
    graphOf (tableToFun τ) = τ := by
  ext ⟨p, q⟩
  simp only [graphOf, tableToFun, Set.mem_ofPred_eq]
  cases hdec : Classical.dec (∃ q', (p, q') ∈ τ) with
  | isTrue h =>
    simp only [Option.some.injEq]
    constructor
    · intro heq; rw [← heq]; exact Classical.choose_spec h
    · intro hpq; exact hτ p _ q (Classical.choose_spec h) hpq
  | isFalse h =>
    constructor
    · intro heq; cases heq
    · intro hpq; exact False.elim (h ⟨q, hpq⟩)

/-- Partial `1DFA` simulating a deterministic `1-LA` `M` on state space `Q × (Q → Option Q)` of
size `n · (n + 1)^n` (`main.tex:1126-1128`, [PP14, Thm. 2]). -/
noncomputable def detOneLAToPartialDFA (M : OneLimitedAutomaton Q α Γ) :
    PartialDFA α (Q × (Q → Option Q)) where
  step qf a :=
    match Classical.dec (∃ p' γ d, (p', γ, d) ∈ M.step qf.1 (.sym (M.ofInput a))) with
    | isTrue h =>
      let p' := Classical.choose h
      let h1 := Classical.choose_spec h
      let γ := Classical.choose h1
      let h2 := Classical.choose_spec h1
      let d := Classical.choose h2
      let f' := tableToFun (nextTable M (graphOf qf.2) (.sym γ))
      match d with
      | .right => some (p', f')
      | .left => ((qf.2 p').bind f').map (fun q' => (q', f'))
    | isFalse _ => none
  start := (M.start, tableToFun (initTable M))
  accept := { qf | ∃ q' ∈ M.accept, (qf.1, q') ∈ nextTable M (graphOf qf.2) .rend }

private lemma detOneLAToPartialDFA_eval_spec {M : OneLimitedAutomaton Q α Γ}
    (hdet : M.IsDeterministic) (w : List α) :
    (∀ qt, qt ∈ (oneLAToNFA M).evalFrom {(M.start, initTable M)} w →
      ∃ qf, (detOneLAToPartialDFA M).eval w = some qf ∧ qt = (qf.1, graphOf qf.2)) ∧
    (∀ qf, (detOneLAToPartialDFA M).eval w = some qf →
      (qf.1, graphOf qf.2) ∈ (oneLAToNFA M).evalFrom {(M.start, initTable M)} w ∧
      IsFunctional (graphOf qf.2)) := by
  induction w using List.reverseRecOn with
  | nil =>
    have hf0 := isFunctional_initTable hdet
    have hg0 : graphOf (tableToFun (initTable M)) = initTable M := graphOf_tableToFun hf0
    constructor
    · intro qt hqt
      simp only [NFA.evalFrom_nil, Set.mem_singleton_iff] at hqt
      refine ⟨(M.start, tableToFun (initTable M)), PartialDFA.eval_nil _, ?_⟩
      rw [hqt, hg0]
    · intro qf hqf
      simp only [PartialDFA.eval_nil, detOneLAToPartialDFA, Option.some.injEq] at hqf
      subst hqf
      rw [hg0]
      exact ⟨Set.mem_singleton _, hf0⟩
  | append_singleton w a ih =>
    rcases ih with ⟨ih1, ih2⟩
    constructor
    · intro qt' hmem
      rw [NFA.evalFrom_append, NFA.evalFrom_singleton, NFA.mem_stepSet] at hmem
      rcases hmem with ⟨qt, hqt, hstep⟩
      rw [mem_oneLAToNFA_step_iff] at hstep
      rcases hstep with ⟨p', γ, d, htr, hτ', hd⟩
      rcases ih1 qt hqt with ⟨qf, hqf_eval, rfl⟩
      have hqf_func : IsFunctional (graphOf qf.2) := (ih2 qf hqf_eval).2
      have hne : ∃ p₁ γ₁ d₁, (p₁, γ₁, d₁) ∈ M.step qf.1 (.sym (M.ofInput a)) :=
        ⟨p', γ, d, htr⟩
      have hf'_func : IsFunctional (nextTable M (graphOf qf.2) (.sym γ)) :=
        isFunctional_nextTable hdet hqf_func (.sym γ)
      have hgf' : graphOf (tableToFun (nextTable M (graphOf qf.2) (.sym γ))) =
          nextTable M (graphOf qf.2) (.sym γ) := graphOf_tableToFun hf'_func
      rw [PartialDFA.eval_append, hqf_eval, PartialDFA.evalFrom_cons]
      have hstep_eq : (detOneLAToPartialDFA M).step qf a =
          match d with
          | .right => some (p', tableToFun (nextTable M (graphOf qf.2) (.sym γ)))
          | .left =>
            ((qf.2 p').bind (tableToFun (nextTable M (graphOf qf.2) (.sym γ)))).map
              (fun q' => (q', tableToFun (nextTable M (graphOf qf.2) (.sym γ)))) := by
        dsimp only [detOneLAToPartialDFA]
        cases hdec : Classical.dec
            (∃ p₁ γ₁ d₁, (p₁, γ₁, d₁) ∈ M.step qf.1 (.sym (M.ofInput a))) with
        | isFalse hn => exact False.elim (hn hne)
        | isTrue h =>
          set p0 := Classical.choose h
          set γ0 := Classical.choose (Classical.choose_spec h)
          set d0 := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
          have hspec : (p0, γ0, d0) ∈ M.step qf.1 (.sym (M.ofInput a)) :=
            Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
          have heq_tr := (OneLimitedAutomaton.isDeterministic_iff M).mp hdet
            qf.1 (.sym (M.ofInput a)) hspec htr
          have hp_eq : p0 = p' := congrArg Prod.fst heq_tr
          have hγ_eq : γ0 = γ := congrArg (fun x => x.2.1) heq_tr
          have hd_eq : d0 = d := congrArg (fun x => x.2.2) heq_tr
          change (match d0 with
            | .right => some (p0, tableToFun (nextTable M (graphOf qf.2) (.sym γ0)))
            | .left =>
              ((qf.2 p0).bind (tableToFun (nextTable M (graphOf qf.2) (.sym γ0)))).map
                (fun q' => (q', tableToFun (nextTable M (graphOf qf.2) (.sym γ0))))) = _
          rw [hp_eq, hγ_eq, hd_eq]
          cases d <;> rfl
      rw [hstep_eq]
      cases d with
      | right =>
        simp only [PartialDFA.evalFrom_nil]
        refine ⟨(p', tableToFun (nextTable M (graphOf qf.2) (.sym γ))), rfl, ?_⟩
        ext
        · exact hd
        · rw [hτ', hgf']
      | left =>
        rcases hd with ⟨r, hr1, hr2⟩
        have hfp : qf.2 p' = some r := hr1
        have hfr : tableToFun (nextTable M (graphOf qf.2) (.sym γ)) r = some qt'.1 := by
          have : (r, qt'.1) ∈ graphOf (tableToFun (nextTable M (graphOf qf.2) (.sym γ))) := by
            rw [hgf', ← hτ']; exact hr2
          exact this
        simp only [hfp, Option.bind_some, hfr, Option.map_some, PartialDFA.evalFrom_nil]
        refine ⟨(qt'.1, tableToFun (nextTable M (graphOf qf.2) (.sym γ))), rfl, ?_⟩
        ext
        · rfl
        · rw [hτ', hgf']
    · intro qf' hqf'_eval
      rw [PartialDFA.eval_append] at hqf'_eval
      cases hprev : (detOneLAToPartialDFA M).eval w with
      | none =>
        rw [hprev, PartialDFA.evalFrom_none] at hqf'_eval
        cases hqf'_eval
      | some qf =>
        rw [hprev, PartialDFA.evalFrom_cons] at hqf'_eval
        rcases ih2 qf hprev with ⟨hqf_mem, hqf_func⟩
        change (detOneLAToPartialDFA M).evalFrom ((detOneLAToPartialDFA M).step qf a) [] =
          some qf' at hqf'_eval
        have hstep_eq : (detOneLAToPartialDFA M).step qf a = some qf' := by
          cases hst : (detOneLAToPartialDFA M).step qf a with
          | none => rw [hst, PartialDFA.evalFrom_none] at hqf'_eval; cases hqf'_eval
          | some x => rw [hst, PartialDFA.evalFrom_nil] at hqf'_eval; exact hqf'_eval
        dsimp only [detOneLAToPartialDFA] at hstep_eq
        cases hdec : Classical.dec
            (∃ p₁ γ₁ d₁, (p₁, γ₁, d₁) ∈ M.step qf.1 (.sym (M.ofInput a))) with
        | isFalse _ =>
          rw [hdec] at hstep_eq
          cases hstep_eq
        | isTrue hne =>
          rw [hdec] at hstep_eq
          dsimp only at hstep_eq
          set p' := Classical.choose hne
          set γ := Classical.choose (Classical.choose_spec hne)
          set d := Classical.choose (Classical.choose_spec (Classical.choose_spec hne))
          have htr : (p', γ, d) ∈ M.step qf.1 (.sym (M.ofInput a)) :=
            Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hne))
          have hf'_func : IsFunctional (nextTable M (graphOf qf.2) (.sym γ)) :=
            isFunctional_nextTable hdet hqf_func (.sym γ)
          have hgf' : graphOf (tableToFun (nextTable M (graphOf qf.2) (.sym γ))) =
              nextTable M (graphOf qf.2) (.sym γ) := graphOf_tableToFun hf'_func
          cases hd : d with
          | right =>
            rw [hd] at hstep_eq htr
            simp only [Option.some.injEq] at hstep_eq
            subst hstep_eq
            refine ⟨?_, by rw [hgf']; exact hf'_func⟩
            rw [NFA.evalFrom_append, NFA.evalFrom_singleton, NFA.mem_stepSet]
            refine ⟨(qf.1, graphOf qf.2), hqf_mem, ?_⟩
            rw [mem_oneLAToNFA_step_iff]
            exact ⟨p', γ, Dir.right, htr, hgf', rfl⟩
          | left =>
            rw [hd] at hstep_eq htr
            cases hfp : qf.2 p' with
            | none => rw [hfp] at hstep_eq; simp at hstep_eq
            | some r =>
              rw [hfp, Option.bind_some] at hstep_eq
              cases hfr : tableToFun (nextTable M (graphOf qf.2) (.sym γ)) r with
              | none => rw [hfr] at hstep_eq; simp at hstep_eq
              | some q' =>
                rw [hfr, Option.map_some, Option.some.injEq] at hstep_eq
                subst hstep_eq
                refine ⟨?_, by rw [hgf']; exact hf'_func⟩
                rw [NFA.evalFrom_append, NFA.evalFrom_singleton, NFA.mem_stepSet]
                refine ⟨(qf.1, graphOf qf.2), hqf_mem, ?_⟩
                rw [mem_oneLAToNFA_step_iff]
                refine ⟨p', γ, Dir.left, htr, hgf', r, hfp, ?_⟩
                exact hfr

/-- `detOneLAToPartialDFA M` accepts the exact language of any deterministic `1-LA` `M`. -/
theorem accepts_detOneLAToPartialDFA {M : OneLimitedAutomaton Q α Γ}
    (hdet : M.IsDeterministic) :
    (detOneLAToPartialDFA M).accepts = M.language := by
  rw [← accepts_oneLAToNFA M]
  ext w
  rw [PartialDFA.mem_accepts_iff, NFA.mem_accepts]
  change (∃ qf ∈ (detOneLAToPartialDFA M).accept, (detOneLAToPartialDFA M).eval w = some qf) ↔
    ∃ qt ∈ (oneLAToNFA M).accept, qt ∈ (oneLAToNFA M).evalFrom (oneLAToNFA M).start w
  rw [oneLAToNFA_start]
  rcases detOneLAToPartialDFA_eval_spec hdet w with ⟨h1, h2⟩
  constructor
  · rintro ⟨qf, hacc, hev⟩
    refine ⟨(qf.1, graphOf qf.2), ?_, (h2 qf hev).1⟩
    rw [mem_oneLAToNFA_accept_iff]
    exact hacc
  · rintro ⟨qt, hacc, hmem⟩
    rw [mem_oneLAToNFA_accept_iff] at hacc
    rcases h1 qt hmem with ⟨qf, hev, rfl⟩
    exact ⟨qf, hacc, hev⟩

/-- Every `n`-state deterministic `1-LA` can be simulated by a partial `1DFA` and by a `1NFA`
with `n · (n + 1)^n` states (Pighizzini–Pisoni 2014, Theorem 2). -/
theorem det_oneLA_to_partialDFA_and_nfa_bound.{u, v, w} {Q : Type u} {α : Type v} {Γ : Type w}
    [Fintype Q] (M : OneLimitedAutomaton Q α Γ) (hdet : M.IsDeterministic) :
    (∃ (S : Type u) (_ : Fintype S) (D : PartialDFA α S),
      D.accepts = M.language ∧
      Fintype.card S = Fintype.card Q * (Fintype.card Q + 1) ^ Fintype.card Q) ∧
    (∃ (S : Type u) (_ : Fintype S) (N : NFA α S),
      N.accepts = M.language ∧
      Fintype.card S = Fintype.card Q * (Fintype.card Q + 1) ^ Fintype.card Q) := by
  classical
  have hcard : Fintype.card (Q × (Q → Option Q)) =
      Fintype.card Q * (Fintype.card Q + 1) ^ Fintype.card Q := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_option]
  refine ⟨⟨Q × (Q → Option Q), inferInstance, detOneLAToPartialDFA M,
      accepts_detOneLAToPartialDFA hdet, hcard⟩,
    ⟨Q × (Q → Option Q), inferInstance, (detOneLAToPartialDFA M).toNFA,
      (PartialDFA.accepts_toNFA _).trans (accepts_detOneLAToPartialDFA hdet), hcard⟩⟩

/-- **Theorem 8 (`th:upperDetAM`, `main.tex:1126-1128`)**: Each `n`-state deterministic
always-marking `1-LA` can be simulated by a partial `1DFA` and by a `1NFA` with
`n · (n + 1)^n` states, and by a complete `1DFA` with `n · (n + 1)^n + 1` states. -/
theorem dam_to_partialDFA_and_nfa_bound.{u, v} {Q : Type u} {α : Type v} [Fintype Q]
    (M : OneLimitedAutomaton Q α (MarkedSym α))
    (hdet : M.IsDeterministic) (_ham : M.IsAlwaysMarking) :
    (∃ (S : Type u) (_ : Fintype S) (D : PartialDFA α S),
      D.accepts = M.language ∧
      Fintype.card S = Fintype.card Q * (Fintype.card Q + 1) ^ Fintype.card Q) ∧
    (∃ (S : Type u) (_ : Fintype S) (N : NFA α S),
      N.accepts = M.language ∧
      Fintype.card S = Fintype.card Q * (Fintype.card Q + 1) ^ Fintype.card Q) ∧
    (∃ (S : Type u) (_ : Fintype S) (D : DFA α S),
      D.accepts = M.language ∧
      Fintype.card S = Fintype.card Q * (Fintype.card Q + 1) ^ Fintype.card Q + 1) := by
  classical
  rcases det_oneLA_to_partialDFA_and_nfa_bound M hdet with ⟨h1, h2⟩
  refine ⟨h1, h2, Option (Q × (Q → Option Q)), inferInstance,
    (detOneLAToPartialDFA M).toDFA,
    (PartialDFA.accepts_toDFA _).trans (accepts_detOneLAToPartialDFA hdet), ?_⟩
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fun, Fintype.card_option]

/-! ### Sharpness of Partial vs. Complete `1DFA` at `n = 1` for Theorem 8 -/

/-- A `1`-state deterministic always-marking `1-LA` over `Bool` (`{false, true}`) whose accepted
language requires at least `3 > 1 · (1 + 1)^1` states on any complete `1DFA`. -/
def completeDFASharpnessM : OneLimitedAutomaton Unit Bool (MarkedSym Bool) where
  ofInput := MarkedSym.ofInput
  step _
    | .lend => {((), .marked false, Dir.right)}
    | .rend => {((), .marked false, Dir.right)}
    | .sym (.unmarked false) => {((), .marked false, Dir.right)}
    | .sym (.marked false) => ∅
    | .sym (.unmarked true) => {((), .marked true, Dir.left)}
    | .sym (.marked true) => {((), .marked true, Dir.right)}
  start := ()
  accept := {()}

/-- `completeDFASharpnessM` is deterministic. -/
lemma completeDFASharpnessM_isDeterministic : completeDFASharpnessM.IsDeterministic := by
  rw [OneLimitedAutomaton.isDeterministic_iff]
  intro q s
  cases s with
  | lend => exact Set.subsingleton_singleton
  | rend => exact Set.subsingleton_singleton
  | sym m =>
    cases m with
    | unmarked b => cases b <;> exact Set.subsingleton_singleton
    | marked b =>
      cases b
      · exact Set.subsingleton_empty
      · exact Set.subsingleton_singleton

/-- `completeDFASharpnessM` is always-marking. -/
lemma completeDFASharpnessM_isAlwaysMarking : completeDFASharpnessM.IsAlwaysMarking := by
  rw [OneLimitedAutomaton.isAlwaysMarking_iff]
  refine ⟨rfl, ?_⟩
  intro q a q' γ' d h
  cases a <;>
    (simp only [completeDFASharpnessM, Set.mem_singleton_iff, Prod.mk.injEq] at h; exact h.2.1)

private lemma sharpness_accepts_nil : [] ∈ completeDFASharpnessM.language := by
  rw [OneLimitedAutomaton.mem_language_iff, OneLimitedAutomaton.accepts_iff]
  refine ⟨⟨(), ⟨2, by simp⟩, (completeDFASharpnessM.initCfg []).tape,
    (completeDFASharpnessM.initCfg []).visited⟩, ?_,
    (OneLimitedAutomaton.isAcceptingCfg_iff _ _).mpr ⟨rfl, rfl⟩⟩
  rw [OneLimitedAutomaton.reachable_iff]
  refine Relation.ReflTransGen.single ?_
  rw [OneLimitedAutomaton.step_rend_iff _ (by simp)]
  exact ⟨.marked false, Dir.right, by simp [completeDFASharpnessM], by simp, rfl, rfl⟩

private lemma sharpness_accepts_false : [false] ∈ completeDFASharpnessM.language := by
  rw [OneLimitedAutomaton.mem_language_iff, OneLimitedAutomaton.accepts_iff]
  let tape1 : Fin 1 → MarkedSym Bool := fun _ => .marked false
  let vis1 : Fin 1 → Bool := fun _ => true
  have h1 : completeDFASharpnessM.Step [false] (completeDFASharpnessM.initCfg [false])
      ⟨(), ⟨2, by simp⟩, tape1, vis1⟩ := by
    rw [OneLimitedAutomaton.step_cell_iff _ (by simp) (by simp)]
    refine ⟨.marked false, Dir.right, by simp [completeDFASharpnessM], by simp, ?_, ?_⟩
    · simp only [OneLimitedAutomaton.initCfg_visited, Bool.false_eq_true, ite_false]
      funext i; fin_cases i; simp [tape1]
    · funext i; fin_cases i; simp [vis1]
  have h2 : completeDFASharpnessM.Step [false] ⟨(), ⟨2, by simp⟩, tape1, vis1⟩
      ⟨(), ⟨3, by simp⟩, tape1, vis1⟩ := by
    rw [OneLimitedAutomaton.step_rend_iff _ (by simp)]
    exact ⟨.marked false, Dir.right, by simp [completeDFASharpnessM], by simp, rfl, rfl⟩
  exact ⟨⟨(), ⟨3, by simp⟩, tape1, vis1⟩,
    (OneLimitedAutomaton.reachable_iff _ _ _).mpr ((Relation.ReflTransGen.single h1).tail h2),
    (OneLimitedAutomaton.isAcceptingCfg_iff _ _).mpr ⟨rfl, rfl⟩⟩

private lemma sharpness_accepts_true : [true] ∈ completeDFASharpnessM.language := by
  rw [OneLimitedAutomaton.mem_language_iff, OneLimitedAutomaton.accepts_iff]
  let tape1 : Fin 1 → MarkedSym Bool := fun _ => .marked true
  let vis1 : Fin 1 → Bool := fun _ => true
  have h1 : completeDFASharpnessM.Step [true] (completeDFASharpnessM.initCfg [true])
      ⟨(), ⟨0, by simp⟩, tape1, vis1⟩ := by
    rw [OneLimitedAutomaton.step_cell_iff _ (by simp) (by simp)]
    refine ⟨.marked true, Dir.left, by simp [completeDFASharpnessM], by simp, ?_, ?_⟩
    · simp only [OneLimitedAutomaton.initCfg_visited, Bool.false_eq_true, ite_false]
      funext i; fin_cases i; simp [tape1]
    · funext i; fin_cases i; simp [vis1]
  have h2 : completeDFASharpnessM.Step [true] ⟨(), ⟨0, by simp⟩, tape1, vis1⟩
      ⟨(), ⟨1, by simp⟩, tape1, vis1⟩ := by
    rw [OneLimitedAutomaton.step_lend_iff _ rfl]
    exact ⟨.marked false, by simp [completeDFASharpnessM], rfl, rfl, rfl⟩
  have h3 : completeDFASharpnessM.Step [true] ⟨(), ⟨1, by simp⟩, tape1, vis1⟩
      ⟨(), ⟨2, by simp⟩, tape1, vis1⟩ := by
    rw [OneLimitedAutomaton.step_cell_iff _ (by simp) (by simp)]
    refine ⟨.marked true, Dir.right, by simp [completeDFASharpnessM, tape1], by simp, ?_, ?_⟩
    · simp [vis1]
    · funext i; fin_cases i; simp [vis1]
  have h4 : completeDFASharpnessM.Step [true] ⟨(), ⟨2, by simp⟩, tape1, vis1⟩
      ⟨(), ⟨3, by simp⟩, tape1, vis1⟩ := by
    rw [OneLimitedAutomaton.step_rend_iff _ (by simp)]
    exact ⟨.marked false, Dir.right, by simp [completeDFASharpnessM], by simp, rfl, rfl⟩
  exact ⟨⟨(), ⟨3, by simp⟩, tape1, vis1⟩,
    (OneLimitedAutomaton.reachable_iff _ _ _).mpr
      ((((Relation.ReflTransGen.single h1).tail h2).tail h3).tail h4),
    (OneLimitedAutomaton.isAcceptingCfg_iff _ _).mpr ⟨rfl, rfl⟩⟩

private lemma sharpness_not_accepts_false_true (z : List Bool) :
    ([false, true] ++ z) ∉ completeDFASharpnessM.language := by
  set w := [false, true] ++ z
  rw [OneLimitedAutomaton.mem_language_iff, OneLimitedAutomaton.accepts_iff]
  rintro ⟨c, hreach, hacc⟩
  rw [OneLimitedAutomaton.reachable_iff] at hreach
  rw [OneLimitedAutomaton.isAcceptingCfg_iff] at hacc
  have hw_len : 2 ≤ w.length := by simp [w]
  have hw0 : w[0]'(by omega) = false := rfl
  have hw1 : w[1]'(by omega) = true := rfl
  let c1 : OneLimitedAutomaton.Cfg Unit (MarkedSym Bool) w :=
    ⟨(), ⟨2, by omega⟩,
      Function.update (completeDFASharpnessM.initCfg w).tape ⟨0, by omega⟩ (.marked false),
      Function.update (completeDFASharpnessM.initCfg w).visited ⟨0, by omega⟩ true⟩
  have hstep1 : completeDFASharpnessM.Step w (completeDFASharpnessM.initCfg w) c1 := by
    rw [OneLimitedAutomaton.step_cell_iff _ (by simp) (by simp; omega)]
    refine ⟨.marked false, Dir.right, ?_, by simp [c1], ?_, ?_⟩
    · simp [completeDFASharpnessM, hw0]
    · simp [c1]
    · simp [c1]
  let c2 : OneLimitedAutomaton.Cfg Unit (MarkedSym Bool) w :=
    ⟨(), ⟨1, by omega⟩,
      Function.update c1.tape ⟨1, by omega⟩ (.marked true),
      Function.update c1.visited ⟨1, by omega⟩ true⟩
  have hstep2 : completeDFASharpnessM.Step w c1 c2 := by
    rw [OneLimitedAutomaton.step_cell_iff _ (by simp [c1]) (by simp [c1]; omega)]
    refine ⟨.marked true, Dir.left, ?_, by simp [c1, c2], ?_, ?_⟩
    · simp [completeDFASharpnessM, c1, hw1]
    · simp [c1, c2]
    · simp [c1, c2]
  have hstuck : ∀ c', ¬ completeDFASharpnessM.Step w c2 c' := by
    intro c' hs
    rw [OneLimitedAutomaton.step_cell_iff _ (by simp [c2]) (by simp [c2]; omega)] at hs
    rcases hs with ⟨_, _, htr, -, -, -⟩
    have hidx : (⟨c2.pos.val - 1, by simp [c2]; omega⟩ : Fin w.length) = ⟨0, by omega⟩ :=
      Fin.ext (by simp [c2])
    rw [hidx] at htr
    simp [completeDFASharpnessM, c2, c1] at htr
  have hc_pos : c.pos.val = w.length + 2 := hacc.1
  rcases Relation.ReflTransGen.cases_head hreach with heq0 | ⟨x1, hx1, hrest1⟩
  · have h1 := congrArg (fun x => x.pos.val) heq0; simp at h1; omega
  · have hx1_eq := completeDFASharpnessM_isDeterministic.step_unique hx1 hstep1
    subst hx1_eq
    rcases Relation.ReflTransGen.cases_head hrest1 with heq1 | ⟨x2, hx2, hrest2⟩
    · have h1 := congrArg (fun x => x.pos.val) heq1; simp [c1] at h1; omega
    · have hx2_eq := completeDFASharpnessM_isDeterministic.step_unique hx2 hstep2
      subst hx2_eq
      rcases Relation.ReflTransGen.cases_head hrest2 with heq2 | ⟨x3, hx3, _⟩
      · have h1 := congrArg (fun x => x.pos.val) heq2; simp [c2] at h1; omega
      · exact hstuck x3 hx3

/-- **Complete-`1DFA` sharpness at `n = 1` for Theorem 8 (`th:upperDetAM`)**:
`completeDFASharpnessM` is a `1`-state `D-AM-1-LA` (`1 · (1 + 1)^1 = 2`), yet every complete
Mathlib `DFA` accepting its language has at least `3` states (distinguished by prefixes
`[]`, `[false]`, `[false, true]`). This confirms that Theorem 8 (`n · (n + 1)^n` states) applies
to partial `1DFA`s, while complete `1DFA`s require the `+ 1` sink state (`n · (n + 1)^n + 1`). -/
theorem complete_dfa_sharpness_n1 {Q : Type*} [Fintype Q] (D : DFA Bool Q)
    (hL : D.accepts = completeDFASharpnessM.language) :
    3 ≤ Fintype.card Q := by
  let u : Fin 3 → List Bool
    | ⟨0, _⟩ => []
    | ⟨1, _⟩ => [false]
    | ⟨2, _⟩ => [false, true]
  have h3 : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
  rw [← h3]
  refine dfa_card_ge_of_distinguishable D u ?_
  intro i j hne
  rw [hL]
  fin_cases i <;> fin_cases j
  · exact absurd rfl hne
  · refine ⟨[true], ?_⟩
    exact ⟨fun _ => sharpness_not_accepts_false_true [], fun _ => sharpness_accepts_true⟩
  · refine ⟨[], ?_⟩
    exact ⟨fun _ => sharpness_not_accepts_false_true [], fun _ => sharpness_accepts_nil⟩
  · refine ⟨[true], ?_⟩
    exact ⟨fun h => absurd h (sharpness_not_accepts_false_true []),
      fun hn => absurd sharpness_accepts_true hn⟩
  · exact absurd rfl hne
  · refine ⟨[], ?_⟩
    exact ⟨fun _ => sharpness_not_accepts_false_true [], fun _ => sharpness_accepts_false⟩
  · refine ⟨[], ?_⟩
    exact ⟨fun h => absurd h (sharpness_not_accepts_false_true []),
      fun hn => absurd sharpness_accepts_nil hn⟩
  · refine ⟨[], ?_⟩
    exact ⟨fun h => absurd h (sharpness_not_accepts_false_true []),
      fun hn => absurd sharpness_accepts_false hn⟩
  · exact absurd rfl hne

end DeterministicUpper

end Papers.arxiv_2309_02763
