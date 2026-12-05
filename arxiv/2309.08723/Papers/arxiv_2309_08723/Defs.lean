module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Radionova, Alexander Okhotin,
   "Sweeping Permutation Automata", arXiv:2309.08723, https://arxiv.org/abs/2309.08723, DOI:
   https://doi.org/10.4204/EPTCS.388.11. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Computability.DFA
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sweeping Permutation Automata: Core Definitions

Core definitions and basic structural properties for Maria Radionova and Alexander Okhotin,
*Sweeping Permutation Automata* (`arXiv:2309.08723`, Section 2, `main.tex:191-268`), together with
the state-complexity functions `G(k, ℓ, m)` and `F(n)` (`main.tex:483, 636-641`).

## Main definitions

* `Papers.arxiv_2309_08723.IsPermDFA`: one-way permutation automaton (1PerFA) as a `DFA` whose
  transition map by every symbol is a bijection (`main.tex:193-194`).
* `Papers.arxiv_2309_08723.SweepingPermAutomaton`: sweeping permutation automaton (2PerFA)
  (`main.tex:211-255`).
* `Papers.arxiv_2309_08723.SweepingPermAutomaton.Config`, `nextConfig`, `runSteps`, `accepts`:
  configurations, deterministic one-step transitions, multi-step execution, and recognized language
  (`main.tex:234-255`).
* `Papers.arxiv_2309_08723.G`, `Papers.arxiv_2309_08723.F`: the exact transformation state
  bound `G(k, ℓ, m) = k * C(ℓ, m) * C(k - 1, ℓ - m) * (ℓ - m)!` and its maximum `F(n)` over valid
  state partitions (`main.tex:483, 636-641`).

## Main results

* `SweepingPermAutomaton.runSteps_inj`: a 2PerFA never repeats a configuration (`main.tex:259-268`).
* `SweepingPermAutomaton.exists_runSteps_none`: every finite 2PerFA halts on every input string.
* `SweepingPermAutomaton.accepts_ofPermDFA` and
  `SweepingPermAutomaton.exists_permDFA_of_isEmpty_QMinus`: equivalence between 1PerFA and 2PerFA
  with no left-moving states (`main.tex:257`).
* `exists_permDFA_fin_of_le`: padding a 1PerFA to any larger finite state count without changing
  its language.
-/

public section

namespace Papers.arxiv_2309_08723

/-! ### One-way permutation automata (1PerFA) -/

/-- A one-way deterministic finite automaton `M : DFA α σ` is a one-way permutation automaton
(1PerFA) if the transition function induced by each symbol `a : α` is a bijection on `σ`
(`main.tex:193-194`). -/
def IsPermDFA {α σ : Type*} (M : DFA α σ) : Prop :=
  ∀ a : α, Function.Bijective (fun s ↦ M.step s a)

/-- Characterization of `IsPermDFA` in terms of bijectivity of each symbol transition. -/
theorem isPermDFA_iff {α σ : Type*} (M : DFA α σ) :
    IsPermDFA M ↔ ∀ a : α, Function.Bijective (fun s ↦ M.step s a) := by
  rfl

/-- Reindexing a 1PerFA along a bijection of state types preserves `IsPermDFA`. -/
theorem isPermDFA_reindex {α σ σ' : Type*} {M : DFA α σ} (hM : IsPermDFA M) (e : σ ≃ σ') :
    IsPermDFA (DFA.reindex e M) := by
  intro a
  have hstep : (fun s ↦ (DFA.reindex e M).step s a) = e ∘ (fun s ↦ M.step s a) ∘ e.symm := rfl
  rw [hstep]
  exact e.bijective.comp ((hM a).comp e.symm.bijective)

/-- A 1PerFA on `σ` with `Fintype.card σ ≤ N` can be padded with unreachable rejecting states
(acted on trivially by every symbol) to a 1PerFA on `Fin N` recognizing the same language. -/
theorem exists_permDFA_fin_of_le {α σ : Type*} [Fintype σ] {M : DFA α σ}
    (hM : IsPermDFA M) {N : ℕ} (hN : Fintype.card σ ≤ N) :
    ∃ M' : DFA α (Fin N), IsPermDFA M' ∧ M'.accepts = M.accepts := by
  let Mpad : DFA α (σ ⊕ Fin (N - Fintype.card σ)) :=
    { step := fun s a ↦ match s with
        | Sum.inl q => Sum.inl (M.step q a)
        | Sum.inr i => Sum.inr i
      start := Sum.inl M.start
      accept := Sum.inl '' M.accept }
  have hpad_perm : IsPermDFA Mpad := by
    intro a
    refine ⟨?_, ?_⟩
    · rintro (q₁ | i₁) (q₂ | i₂) h
      · exact congrArg Sum.inl ((hM a).injective (Sum.inl.inj h))
      · cases h
      · cases h
      · exact congrArg Sum.inr (Sum.inr.inj h)
    · rintro (q | i)
      · obtain ⟨q₀, hq₀⟩ := (hM a).surjective q
        exact ⟨Sum.inl q₀, congrArg Sum.inl hq₀⟩
      · exact ⟨Sum.inr i, rfl⟩
  have hpad_evalFrom : ∀ (q : σ) (w : List α),
      Mpad.evalFrom (Sum.inl q) w = Sum.inl (M.evalFrom q w) := by
    intro q w
    induction w generalizing q with
    | nil => rfl
    | cons a w ih =>
      simp only [DFA.evalFrom_cons]
      exact ih (M.step q a)
  have hpad_acc : Mpad.accepts = M.accepts := by
    ext w
    simp only [DFA.mem_accepts, DFA.eval]
    change Mpad.evalFrom (Sum.inl M.start) w ∈ Sum.inl '' M.accept ↔
      M.evalFrom M.start w ∈ M.accept
    rw [hpad_evalFrom]
    exact ⟨fun ⟨q, hq, hEq⟩ ↦ Sum.inl.inj hEq ▸ hq, fun h ↦ ⟨_, h, rfl⟩⟩
  have hcard : Fintype.card (σ ⊕ Fin (N - Fintype.card σ)) = N := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  let e : (σ ⊕ Fin (N - Fintype.card σ)) ≃ Fin N := Fintype.equivFinOfCardEq hcard
  refine ⟨DFA.reindex e Mpad, isPermDFA_reindex hpad_perm e, ?_⟩
  rw [DFA.accepts_reindex, hpad_acc]

/-! ### Sweeping permutation automata (2PerFA) -/

/-- A sweeping permutation automaton (2PerFA) over alphabet `α` with disjoint sets of right-moving
states `QPlus` and left-moving states `QMinus` (`main.tex:211-255`).

In the paper's notation `A = (Σ, Q_+, Q_-, q_0, δ_a^+, δ_a^-, δ_⊢, δ_⊣, F)`:
* `start` is `q_0 ∈ Q_+`;
* `deltaPlus a` and `deltaMinus a` are the bijections `δ_a^+ : Q_+ → Q_+` and `δ_a^- : Q_- → Q_-`;
* `deltaLeftStart` is `δ_⊢(q_0) ∈ Q_+` (defined for `(q_0, 0) → (δ_⊢(q_0), 1)`);
* `deltaLeft` is the partial restriction `δ_⊢|_{Q_-} : Q_- ⇀ Q_+`;
* `deltaRight` is the partial transition `δ_⊣ : Q_+ ⇀ Q_-`;
* `accept` is `F ⊆ Q_+`, on which `δ_⊣` is undefined. -/
structure SweepingPermAutomaton (α QPlus QMinus : Type*) where
  /-- Initial state `q_0 ∈ Q_+`. -/
  start : QPlus
  /-- Bijective right-moving transition function `δ_a^+ : Q_+ ≃ Q_+` for each symbol `a ∈ α`. -/
  deltaPlus : α → Equiv.Perm QPlus
  /-- Bijective left-moving transition function `δ_a^- : Q_- ≃ Q_-` for each symbol `a ∈ α`. -/
  deltaMinus : α → Equiv.Perm QMinus
  /-- Image `δ_⊢(q_0) ∈ Q_+` of the initial state at the left end-marker `⊢`. -/
  deltaLeftStart : QPlus
  /-- Partial transition function `δ_⊢|_{Q_-} : Q_- ⇀ Q_+` at the left end-marker `⊢`. -/
  deltaLeft : QMinus → Option QPlus
  /-- Partial transition function `δ_⊣ : Q_+ ⇀ Q_-` at the right end-marker `⊣`. -/
  deltaRight : QPlus → Option QMinus
  /-- Set of accepting right-moving states `F ⊆ Q_+`. -/
  accept : Set QPlus
  /-- Injectivity of `δ_⊢` between `q_0` and `Q_-`: no left-moving state maps to `δ_⊢(q_0)`. -/
  deltaLeft_ne_start : ∀ r : QMinus, deltaLeft r ≠ some deltaLeftStart
  /-- Injectivity of `δ_⊢` on `Q_-`. -/
  deltaLeft_inj : ∀ r₁ r₂ q, deltaLeft r₁ = some q → deltaLeft r₂ = some q → r₁ = r₂
  /-- Injectivity of `δ_⊣` on `Q_+`. -/
  deltaRight_inj : ∀ q₁ q₂ r, deltaRight q₁ = some r → deltaRight q₂ = some r → q₁ = q₂
  /-- Accepting states have no transition at the right end-marker `⊣`. -/
  deltaRight_none_of_accept : ∀ q ∈ accept, deltaRight q = none

namespace SweepingPermAutomaton

variable {α QPlus QMinus : Type*}

/-- The full partial transition function `δ_⊢ : ({q_0} ∪ Q_-) ⇀ Q_+`, where `none` represents
the initial state `q_0` at the left end-marker and `some r` represents `r ∈ Q_-`. -/
def deltaLeftFull (A : SweepingPermAutomaton α QPlus QMinus) : Option QMinus → Option QPlus
  | none => some A.deltaLeftStart
  | some r => A.deltaLeft r

/-- `deltaLeftFull` is injective on its domain. -/
theorem deltaLeftFull_inj (A : SweepingPermAutomaton α QPlus QMinus) :
    ∀ x₁ x₂ q, A.deltaLeftFull x₁ = some q → A.deltaLeftFull x₂ = some q → x₁ = x₂ := by
  rintro (_ | r₁) (_ | r₂) q h₁ h₂
  · rfl
  · simp only [deltaLeftFull, Option.some.injEq] at h₁ h₂
    exact absurd (h₂.trans (congrArg some h₁.symm)) (A.deltaLeft_ne_start r₂)
  · simp only [deltaLeftFull, Option.some.injEq] at h₁ h₂
    exact absurd (h₁.trans (congrArg some h₂.symm)) (A.deltaLeft_ne_start r₁)
  · exact congrArg some (A.deltaLeft_inj r₁ r₂ q h₁ h₂)

/-- The set `Q_-^× ⊆ Q_-` of left-moving states with no transition at `⊢`. -/
def undefLeftSet (A : SweepingPermAutomaton α QPlus QMinus) : Set QMinus :=
  { r : QMinus | A.deltaLeft r = none }

/-- Membership in `undefLeftSet`. -/
@[simp]
theorem mem_undefLeftSet (A : SweepingPermAutomaton α QPlus QMinus) (r : QMinus) :
    r ∈ A.undefLeftSet ↔ A.deltaLeft r = none := by
  rfl

/-- The number `m = |Q_-^×|` of left-moving states with no transition at `⊢`. -/
noncomputable def undefLeftCount (A : SweepingPermAutomaton α QPlus QMinus) : ℕ :=
  Nat.card { r : QMinus // A.deltaLeft r = none }

/-- Characterization of `undefLeftCount` as `Nat.card` of the subtype of undefined states. -/
theorem undefLeftCount_eq_natCard (A : SweepingPermAutomaton α QPlus QMinus) :
    A.undefLeftCount = Nat.card { r : QMinus // A.deltaLeft r = none } := by
  rfl

/-- Characterization of `undefLeftCount` as `Fintype.card` of the subtype of undefined states. -/
theorem undefLeftCount_eq_card (A : SweepingPermAutomaton α QPlus QMinus)
    [Fintype { r : QMinus // A.deltaLeft r = none }] :
    A.undefLeftCount = Fintype.card { r : QMinus // A.deltaLeft r = none } := by
  exact Nat.card_eq_fintype_card

/-- The number of states in `Q_-` undefined at `⊢` is at most `|Q_-|`. -/
theorem undefLeftCount_le (A : SweepingPermAutomaton α QPlus QMinus) [Fintype QMinus] :
    A.undefLeftCount ≤ Fintype.card QMinus := by
  classical
  rw [undefLeftCount_eq_card]
  exact Fintype.card_subtype_le _

/-- Since `δ_⊢` maps `{q_0} ⊔ (Q_- \ Q_-^×)` injectively into `Q_+`, we have
`|Q_-| - m ≤ |Q_+| - 1`, equivalently `|Q_-| ≤ |Q_+| - 1 + m` (`main.tex:483`). -/
theorem card_QMinus_le_card_QPlus_pred_add_undefLeftCount
    (A : SweepingPermAutomaton α QPlus QMinus) [Fintype QPlus] [Fintype QMinus] :
    Fintype.card QMinus ≤ Fintype.card QPlus - 1 + A.undefLeftCount := by
  classical
  have hQPlus_pos : 0 < Fintype.card QPlus := Fintype.card_pos_iff.mpr ⟨A.start⟩
  let dom : Finset QMinus := Finset.univ.filter (fun r ↦ (A.deltaLeft r).isSome)
  let undef : Finset QMinus := Finset.univ.filter (fun r ↦ A.deltaLeft r = none)
  have hsplit : dom.card + undef.card = Fintype.card QMinus := by
    have hdisj : Disjoint dom undef := by
      rw [Finset.disjoint_left]
      intro r hr₁ hr₂
      simp only [dom, undef, Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
      rw [hr₂] at hr₁
      exact Bool.false_ne_true hr₁
    have hunion : dom ∪ undef = Finset.univ := by
      ext r
      simp only [dom, undef, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      cases A.deltaLeft r with
      | none => exact Or.inr rfl
      | some _ => exact Or.inl rfl
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hundef : undef.card = A.undefLeftCount := by
    rw [undefLeftCount_eq_card, Fintype.card_subtype]
  let f : Option dom → QPlus := fun x ↦
    match x with
    | none => A.deltaLeftStart
    | some ⟨r, hr⟩ =>
      (A.deltaLeft r).get (Finset.mem_filter.mp hr).2
  have hf_inj : Function.Injective f := by
    rintro (_ | ⟨r₁, hr₁⟩) (_ | ⟨r₂, hr₂⟩) hEq
    · rfl
    · simp only [f] at hEq
      have hsome : A.deltaLeft r₂ = some A.deltaLeftStart := by
        rw [← Option.some_get (Finset.mem_filter.mp hr₂).2, hEq]
      exact absurd hsome (A.deltaLeft_ne_start r₂)
    · simp only [f] at hEq
      have hsome : A.deltaLeft r₁ = some A.deltaLeftStart := by
        rw [← Option.some_get (Finset.mem_filter.mp hr₁).2, ← hEq]
      exact absurd hsome (A.deltaLeft_ne_start r₁)
    · simp only [f] at hEq
      have h1 : A.deltaLeft r₁ = some ((A.deltaLeft r₁).get (Finset.mem_filter.mp hr₁).2) :=
        (Option.some_get _).symm
      have h2 : A.deltaLeft r₂ = some ((A.deltaLeft r₁).get (Finset.mem_filter.mp hr₁).2) := by
        rw [hEq, Option.some_get]
      exact congrArg some (Subtype.ext (A.deltaLeft_inj r₁ r₂ _ h1 h2))
  have hle : dom.card + 1 ≤ Fintype.card QPlus := by
    have := Fintype.card_le_of_injective f hf_inj
    simpa only [Fintype.card_option, Fintype.card_coe] using this
  omega

/-! ### Configurations and computation semantics -/

/-- A configuration `(q, i)` of a 2PerFA on an input of length `m`, where `state : QPlus ⊕ QMinus`
is the current state and `pos : Fin (m + 2)` is the tape position on `⊢ a_1 ... a_m ⊣`
(`pos = 0` is `⊢`, `1 ≤ pos ≤ m` is `a_pos`, and `pos = m + 1` is `⊣`) (`main.tex:236-238`). -/
@[ext]
structure Config (QPlus QMinus : Type*) (m : ℕ) where
  /-- Current state, either right-moving (`Sum.inl`) or left-moving (`Sum.inr`). -/
  state : QPlus ⊕ QMinus
  /-- Current head position on `⊢ w ⊣`, in `{0, 1, ..., m + 1}`. -/
  pos : Fin (m + 2)

/-- The initial configuration `(q_0, 0)` on input `w` (`main.tex:239`). -/
def initConfig (A : SweepingPermAutomaton α QPlus QMinus) (w : List α) :
    Config QPlus QMinus w.length :=
  ⟨Sum.inl A.start, ⟨0, Nat.zero_lt_succ _⟩⟩

/-- The head position of `initConfig` is `0`. -/
@[simp]
theorem initConfig_pos (A : SweepingPermAutomaton α QPlus QMinus) (w : List α) :
    (A.initConfig w).pos = ⟨0, Nat.zero_lt_succ _⟩ := by
  rfl

/-- The state of `initConfig` is `Sum.inl A.start`. -/
@[simp]
theorem initConfig_state (A : SweepingPermAutomaton α QPlus QMinus) (w : List α) :
    (A.initConfig w).state = Sum.inl A.start := by
  rfl

/-- Deterministic single-step transition of a 2PerFA on input `w` (`main.tex:239-251`).
Returns `none` when the computation halts (accepting or rejecting). -/
noncomputable def nextConfig (A : SweepingPermAutomaton α QPlus QMinus) (w : List α)
    (c : Config QPlus QMinus w.length) : Option (Config QPlus QMinus w.length) := by
  classical
  match c with
  | ⟨Sum.inl q, i⟩ =>
    if h0 : i.val = 0 then
      if q = A.start then
        exact some ⟨Sum.inl A.deltaLeftStart, ⟨1, by omega⟩⟩
      else
        exact none
    else if hle : i.val ≤ w.length then
      exact some ⟨Sum.inl (A.deltaPlus (w[i.val - 1]'(by omega)) q), ⟨i.val + 1, by omega⟩⟩
    else
      exact (A.deltaRight q).map (fun r ↦ ⟨Sum.inr r, ⟨w.length, by omega⟩⟩)
  | ⟨Sum.inr r, i⟩ =>
    if h0 : i.val = 0 then
      exact (A.deltaLeft r).map (fun q ↦ ⟨Sum.inl q, ⟨1, by omega⟩⟩)
    else if hle : i.val ≤ w.length then
      exact some ⟨Sum.inr (A.deltaMinus (w[i.val - 1]'(by omega)) r), ⟨i.val - 1, by omega⟩⟩
    else
      exact none

/-- Transition from the initial configuration `(q_0, 0)` moves to `(δ_⊢(q_0), 1)`. -/
@[simp]
theorem nextConfig_init (A : SweepingPermAutomaton α QPlus QMinus) (w : List α) :
    A.nextConfig w (A.initConfig w) = some ⟨Sum.inl A.deltaLeftStart, ⟨1, by omega⟩⟩ := by
  simp only [nextConfig, initConfig, ↓reduceDIte]

/-- Transition from a right-moving state at a tape symbol position `1 ≤ i ≤ w.length`. -/
theorem nextConfig_inl_mid (A : SweepingPermAutomaton α QPlus QMinus) (w : List α)
    (q : QPlus) (i : Fin (w.length + 2)) (h0 : i.val ≠ 0) (hle : i.val ≤ w.length) :
    A.nextConfig w ⟨Sum.inl q, i⟩ =
      some ⟨Sum.inl (A.deltaPlus (w[i.val - 1]'(by omega)) q), ⟨i.val + 1, by omega⟩⟩ := by
  simp only [nextConfig, h0, hle, ↓reduceDIte]

/-- Transition from a right-moving state at the right end-marker `⊣` (`pos = w.length + 1`). -/
@[simp]
theorem nextConfig_inl_right (A : SweepingPermAutomaton α QPlus QMinus) (w : List α)
    (q : QPlus) :
    A.nextConfig w ⟨Sum.inl q, ⟨w.length + 1, by omega⟩⟩ =
      (A.deltaRight q).map (fun r ↦ ⟨Sum.inr r, ⟨w.length, by omega⟩⟩) := by
  have h0 : ¬ (w.length + 1 = 0) := by omega
  have hle : ¬ (w.length + 1 ≤ w.length) := by omega
  simp only [nextConfig, h0, hle, ↓reduceDIte]

/-- Transition from a left-moving state at the left end-marker `⊢` (`pos = 0`). -/
theorem nextConfig_inr_zero (A : SweepingPermAutomaton α QPlus QMinus) (w : List α)
    (r : QMinus) :
    A.nextConfig w ⟨Sum.inr r, ⟨0, Nat.zero_lt_succ _⟩⟩ =
      (A.deltaLeft r).map (fun q ↦ ⟨Sum.inl q, ⟨1, by omega⟩⟩) := by
  simp only [nextConfig, ↓reduceDIte]

/-- Transition from a left-moving state at a tape symbol position `1 ≤ i ≤ w.length`. -/
theorem nextConfig_inr_mid (A : SweepingPermAutomaton α QPlus QMinus) (w : List α)
    (r : QMinus) (i : Fin (w.length + 2)) (h0 : i.val ≠ 0) (hle : i.val ≤ w.length) :
    A.nextConfig w ⟨Sum.inr r, i⟩ =
      some ⟨Sum.inr (A.deltaMinus (w[i.val - 1]'(by omega)) r), ⟨i.val - 1, by omega⟩⟩ := by
  simp only [nextConfig, h0, hle, ↓reduceDIte]

/-- Multi-step execution from an arbitrary starting configuration `c` for `n` steps. -/
noncomputable def runFrom (A : SweepingPermAutomaton α QPlus QMinus) (w : List α)
    (c : Config QPlus QMinus w.length) : ℕ → Option (Config QPlus QMinus w.length)
  | 0 => some c
  | n + 1 => (A.runFrom w c n).bind (A.nextConfig w)

/-- Zero steps of `runFrom` stays at `c`. -/
@[simp]
theorem runFrom_zero (A : SweepingPermAutomaton α QPlus QMinus) (w : List α)
    (c : Config QPlus QMinus w.length) : A.runFrom w c 0 = some c := by
  rfl

/-- Successor step of `runFrom`. -/
@[simp]
theorem runFrom_succ (A : SweepingPermAutomaton α QPlus QMinus) (w : List α)
    (c : Config QPlus QMinus w.length) (n : ℕ) :
    A.runFrom w c (n + 1) = (A.runFrom w c n).bind (A.nextConfig w) := by
  rfl

/-- Additivity of `runFrom`: running `n₁ + n₂` steps equals running `n₁` steps then `n₂` steps. -/
theorem runFrom_add (A : SweepingPermAutomaton α QPlus QMinus) (w : List α)
    (c : Config QPlus QMinus w.length) (n₁ n₂ : ℕ) :
    A.runFrom w c (n₁ + n₂) = (A.runFrom w c n₁).bind (fun c' ↦ A.runFrom w c' n₂) := by
  induction n₂ with
  | zero =>
    simp only [Nat.add_zero, runFrom_zero, Option.bind_fun_some]
  | succ n₂ ih =>
    rw [← Nat.add_assoc, runFrom_succ, ih, Option.bind_assoc]
    rfl

/-- Multi-step execution from the initial configuration `(q_0, 0)` for `n` steps. -/
noncomputable def runSteps (A : SweepingPermAutomaton α QPlus QMinus) (w : List α) (n : ℕ) :
    Option (Config QPlus QMinus w.length) :=
  A.runFrom w (A.initConfig w) n

/-- Zero steps of `runSteps` is the initial configuration. -/
@[simp]
theorem runSteps_zero (A : SweepingPermAutomaton α QPlus QMinus) (w : List α) :
    A.runSteps w 0 = some (A.initConfig w) := by
  rfl

/-- Successor step of `runSteps`. -/
@[simp]
theorem runSteps_succ (A : SweepingPermAutomaton α QPlus QMinus) (w : List α) (n : ℕ) :
    A.runSteps w (n + 1) = (A.runSteps w n).bind (A.nextConfig w) := by
  rfl

/-- Additivity of `runSteps`. -/
theorem runSteps_add (A : SweepingPermAutomaton α QPlus QMinus) (w : List α) (n₁ n₂ : ℕ) :
    A.runSteps w (n₁ + n₂) = (A.runSteps w n₁).bind (fun c' ↦ A.runFrom w c' n₂) := by
  exact A.runFrom_add w (A.initConfig w) n₁ n₂

/-- A configuration is accepting if the head is at `⊣` (`pos = w.length + 1`) in a state
`q ∈ F ⊆ Q_+` (`main.tex:243-244`). -/
def IsAccepting (A : SweepingPermAutomaton α QPlus QMinus) (w : List α)
    (c : Config QPlus QMinus w.length) : Prop :=
  ∃ q ∈ A.accept, c = ⟨Sum.inl q, ⟨w.length + 1, by omega⟩⟩

/-- Characterization of `IsAccepting`. -/
theorem isAccepting_iff (A : SweepingPermAutomaton α QPlus QMinus) (w : List α)
    (c : Config QPlus QMinus w.length) :
    A.IsAccepting w c ↔ ∃ q ∈ A.accept, c = ⟨Sum.inl q, ⟨w.length + 1, by omega⟩⟩ := by
  rfl

/-- No transition can leave an accepting configuration. -/
theorem nextConfig_eq_none_of_isAccepting (A : SweepingPermAutomaton α QPlus QMinus) (w : List α)
    {c : Config QPlus QMinus w.length} (hc : A.IsAccepting w c) :
    A.nextConfig w c = none := by
  obtain ⟨q, hq, rfl⟩ := hc
  rw [nextConfig_inl_right, A.deltaRight_none_of_accept q hq]
  rfl

/-- The language `L(A)` recognized by a 2PerFA `A`: all strings `w ∈ α*` on which the computation
starting from `(q_0, 0)` reaches an accepting configuration (`main.tex:253-254`). -/
def accepts (A : SweepingPermAutomaton α QPlus QMinus) : Language α :=
  { w : List α | ∃ n : ℕ, ∃ c, A.runSteps w n = some c ∧ A.IsAccepting w c }

/-- Membership characterization for `SweepingPermAutomaton.accepts`. -/
theorem mem_accepts_iff (A : SweepingPermAutomaton α QPlus QMinus) (w : List α) :
    w ∈ A.accepts ↔ ∃ n : ℕ, ∃ c, A.runSteps w n = some c ∧ A.IsAccepting w c := by
  rfl

/-! ### Reversibility and non-looping (`main.tex:259-268`) -/

private theorem nextConfig_eq_some_cases (A : SweepingPermAutomaton α QPlus QMinus) (w : List α)
    {c₁ c : Config QPlus QMinus w.length} (h : A.nextConfig w c₁ = some c) :
    (c.state = Sum.inl A.deltaLeftStart ∧ c.pos.val = 1 ∧ c₁ = A.initConfig w) ∨
    (∃ r q, A.deltaLeft r = some q ∧ c = ⟨Sum.inl q, ⟨1, by omega⟩⟩ ∧
      c₁ = ⟨Sum.inr r, ⟨0, Nat.zero_lt_succ _⟩⟩) ∨
    (∃ (q : QPlus) (i : Fin (w.length + 2)) (h0 : i.val ≠ 0) (hle : i.val ≤ w.length),
      c = ⟨Sum.inl (A.deltaPlus (w[i.val - 1]'(by omega)) q), ⟨i.val + 1, by omega⟩⟩ ∧
      c₁ = ⟨Sum.inl q, i⟩) ∨
    (∃ q r, A.deltaRight q = some r ∧ c = ⟨Sum.inr r, ⟨w.length, by omega⟩⟩ ∧
      c₁ = ⟨Sum.inl q, ⟨w.length + 1, by omega⟩⟩) ∨
    (∃ (r : QMinus) (i : Fin (w.length + 2)) (h0 : i.val ≠ 0) (hle : i.val ≤ w.length),
      c = ⟨Sum.inr (A.deltaMinus (w[i.val - 1]'(by omega)) r), ⟨i.val - 1, by omega⟩⟩ ∧
      c₁ = ⟨Sum.inr r, i⟩) := by
  classical
  rcases c₁ with ⟨q | r, i⟩
  · by_cases h0 : i.val = 0
    · by_cases hq : q = A.start
      · simp only [nextConfig, h0, hq, ↓reduceDIte, Option.some.injEq] at h
        cases h
        exact Or.inl ⟨rfl, rfl, Config.ext (congrArg Sum.inl hq) (Fin.ext h0)⟩
      · simp only [nextConfig, h0, hq, ↓reduceDIte, reduceCtorEq] at h
    · by_cases hle : i.val ≤ w.length
      · simp only [nextConfig, h0, hle, ↓reduceDIte, Option.some.injEq] at h
        cases h
        exact Or.inr (Or.inr (Or.inl ⟨q, i, h0, hle, rfl, rfl⟩))
      · simp only [nextConfig, h0, hle, ↓reduceDIte] at h
        cases hR : A.deltaRight q with
        | none => rw [hR] at h; cases h
        | some r =>
          rw [hR, Option.map_some, Option.some.injEq] at h
          have hi : i = ⟨w.length + 1, by omega⟩ :=
            Fin.ext (show i.val = w.length + 1 by have := i.isLt; omega)
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨q, r, hR, h.symm, by rw [hi]⟩)))
  · by_cases h0 : i.val = 0
    · simp only [nextConfig, h0, ↓reduceDIte] at h
      cases hL : A.deltaLeft r with
      | none => rw [hL] at h; cases h
      | some q =>
        rw [hL, Option.map_some, Option.some.injEq] at h
        have hi : i = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext h0
        exact Or.inr (Or.inl ⟨r, q, hL, h.symm, by rw [hi]⟩)
    · by_cases hle : i.val ≤ w.length
      · simp only [nextConfig, h0, hle, ↓reduceDIte, Option.some.injEq] at h
        cases h
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r, i, h0, hle, rfl, rfl⟩)))
      · simp only [nextConfig, h0, hle, ↓reduceDIte, reduceCtorEq] at h

/-- No transition can return to the initial configuration `(q_0, 0)` (`main.tex:266-268`). -/
theorem nextConfig_ne_initConfig (A : SweepingPermAutomaton α QPlus QMinus) (w : List α)
    (c : Config QPlus QMinus w.length) :
    A.nextConfig w c ≠ some (A.initConfig w) := by
  intro h
  rcases A.nextConfig_eq_some_cases w h with
    ⟨_, hpos, _⟩ |
    ⟨_, _, _, hEq, _⟩ |
    ⟨_, i, h0, _, hEq, _⟩ |
    ⟨_, _, _, hEq, _⟩ |
    ⟨_, _, _, _, hEq, _⟩
  · simp only [initConfig] at hpos
    omega
  · have hpos := congrArg (fun x ↦ x.pos.val) hEq
    simp only [initConfig] at hpos
    omega
  · have hpos := congrArg (fun x ↦ x.pos.val) hEq
    simp only [initConfig] at hpos
    omega
  · have hst := congrArg Config.state hEq
    simp only [initConfig] at hst
    cases hst
  · have hst := congrArg Config.state hEq
    simp only [initConfig] at hst
    cases hst

/-- Every configuration has at most one predecessor under `nextConfig` (`main.tex:262-264`). -/
theorem nextConfig_inj (A : SweepingPermAutomaton α QPlus QMinus) (w : List α)
    {c₁ c₂ c : Config QPlus QMinus w.length}
    (h₁ : A.nextConfig w c₁ = some c) (h₂ : A.nextConfig w c₂ = some c) :
    c₁ = c₂ := by
  rcases A.nextConfig_eq_some_cases w h₁ with
    ⟨hst₁, hpos₁, rfl⟩ |
    ⟨r₁, q₁, hL₁, rfl, rfl⟩ |
    ⟨q₁, i₁, h0₁, hle₁, rfl, rfl⟩ |
    ⟨q₁, r₁, hR₁, rfl, rfl⟩ |
    ⟨r₁, i₁, h0₁, hle₁, rfl, rfl⟩ <;>
  rcases A.nextConfig_eq_some_cases w h₂ with
    ⟨hst₂, hpos₂, rfl⟩ |
    ⟨r₂, q₂, hL₂, hEq, rfl⟩ |
    ⟨q₂, i₂, h0₂, hle₂, hEq, rfl⟩ |
    ⟨q₂, r₂, hR₂, hEq, rfl⟩ |
    ⟨r₂, i₂, h0₂, hle₂, hEq, rfl⟩
  · rfl
  · rw [hEq] at hst₁
    exact absurd (hL₂.trans (congrArg some (Sum.inl.inj hst₁))) (A.deltaLeft_ne_start r₂)
  · rw [hEq] at hpos₁
    simp only at hpos₁
    omega
  · rw [hEq] at hst₁
    cases hst₁
  · rw [hEq] at hst₁
    cases hst₁
  · exact absurd (hL₁.trans (congrArg some (Sum.inl.inj hst₂))) (A.deltaLeft_ne_start r₁)
  · have hq : q₁ = q₂ := Sum.inl.inj (congrArg Config.state hEq)
    subst hq
    exact Config.ext (congrArg Sum.inr (A.deltaLeft_inj r₁ r₂ q₁ hL₁ hL₂)) rfl
  · have hpos := congrArg (fun x ↦ x.pos.val) hEq
    simp only at hpos
    omega
  · cases congrArg Config.state hEq
  · cases congrArg Config.state hEq
  · simp only at hpos₂
    omega
  · have hpos := congrArg (fun x ↦ x.pos.val) hEq
    simp only at hpos
    omega
  · have hpos := congrArg (fun x ↦ x.pos.val) hEq
    simp only at hpos
    have hi : i₁ = i₂ := Fin.ext (by omega)
    subst hi
    have hq := (A.deltaPlus (w[i₁.val - 1]'(by omega))).injective
      (Sum.inl.inj (congrArg Config.state hEq))
    rw [hq]
  · cases congrArg Config.state hEq
  · cases congrArg Config.state hEq
  · cases hst₂
  · cases congrArg Config.state hEq
  · cases congrArg Config.state hEq
  · have hr : r₁ = r₂ := Sum.inr.inj (congrArg Config.state hEq)
    subst hr
    exact Config.ext (congrArg Sum.inl (A.deltaRight_inj q₁ q₂ r₁ hR₁ hR₂)) rfl
  · have hpos := congrArg (fun x ↦ x.pos.val) hEq
    simp only at hpos
    omega
  · cases hst₂
  · cases congrArg Config.state hEq
  · cases congrArg Config.state hEq
  · have hpos := congrArg (fun x ↦ x.pos.val) hEq
    simp only at hpos
    omega
  · have hpos := congrArg (fun x ↦ x.pos.val) hEq
    simp only at hpos
    have hi : i₁ = i₂ := Fin.ext (by omega)
    subst hi
    have hr := (A.deltaMinus (w[i₁.val - 1]'(by omega))).injective
      (Sum.inr.inj (congrArg Config.state hEq))
    rw [hr]

/-- A 2PerFA never loops: no configuration appears twice in the computation on `w`
(`main.tex:259-268`). -/
theorem runSteps_inj (A : SweepingPermAutomaton α QPlus QMinus) (w : List α)
    {m n : ℕ} {c : Config QPlus QMinus w.length}
    (hm : A.runSteps w m = some c) (hn : A.runSteps w n = some c) :
    m = n := by
  induction m generalizing n c with
  | zero =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [runSteps_zero, Option.some.injEq] at hm
      rw [runSteps_succ] at hn
      cases hprev : A.runSteps w n with
      | none => rw [hprev] at hn; cases hn
      | some c' =>
        rw [hprev, Option.bind_some, ← hm] at hn
        exact absurd hn (A.nextConfig_ne_initConfig w c')
  | succ m ih =>
    cases n with
    | zero =>
      rw [runSteps_zero, Option.some.injEq] at hn
      rw [runSteps_succ] at hm
      cases hprev : A.runSteps w m with
      | none => rw [hprev] at hm; cases hm
      | some c' =>
        rw [hprev, Option.bind_some, ← hn] at hm
        exact absurd hm (A.nextConfig_ne_initConfig w c')
    | succ n =>
      rw [runSteps_succ] at hm hn
      cases hprev₁ : A.runSteps w m with
      | none => rw [hprev₁] at hm; cases hm
      | some c₁ =>
        cases hprev₂ : A.runSteps w n with
        | none => rw [hprev₂] at hn; cases hn
        | some c₂ =>
          rw [hprev₁, Option.bind_some] at hm
          rw [hprev₂, Option.bind_some] at hn
          have hc : c₁ = c₂ := A.nextConfig_inj w hm hn
          subst hc
          exact congrArg Nat.succ (ih hprev₁ hprev₂)

/-- Every finite 2PerFA halts on every input string `w`. -/
theorem exists_runSteps_none (A : SweepingPermAutomaton α QPlus QMinus)
    [Finite QPlus] [Finite QMinus] (w : List α) :
    ∃ N : ℕ, A.runSteps w N = none := by
  by_contra h
  push Not at h
  have : Finite (Config QPlus QMinus w.length) :=
    Finite.of_injective (fun c : Config QPlus QMinus w.length ↦ (c.state, c.pos))
      (fun c₁ c₂ hEq ↦ Config.ext (congrArg Prod.fst hEq) (congrArg Prod.snd hEq))
  let f : ℕ → Config QPlus QMinus w.length := fun n ↦
    (A.runSteps w n).get (Option.isSome_iff_ne_none.mpr (h n))
  have hf_inj : Function.Injective f := by
    intro m n hEq
    have hm : A.runSteps w m = some (f m) := (Option.some_get _).symm
    have hn : A.runSteps w n = some (f m) := by rw [hEq]; exact (Option.some_get _).symm
    exact A.runSteps_inj w hm hn
  have : Finite ℕ := Finite.of_injective f hf_inj
  exact not_finite ℕ

/-! ### Equivalence of 1PerFA with 2PerFA having `Q_- = ∅` (`main.tex:257`) -/

/-- A one-way permutation automaton viewed as a 2PerFA with empty `Q_- = Empty`
(`main.tex:257`). -/
noncomputable def ofPermDFA {σ : Type*} (M : DFA α σ) (hM : IsPermDFA M) :
    SweepingPermAutomaton α σ Empty where
  start := M.start
  deltaPlus := fun a ↦ Equiv.ofBijective (fun s ↦ M.step s a) (hM a)
  deltaMinus := fun _ ↦ Equiv.refl Empty
  deltaLeftStart := M.start
  deltaLeft := fun r ↦ Empty.elim r
  deltaRight := fun _ ↦ none
  accept := M.accept
  deltaLeft_ne_start := fun r ↦ Empty.elim r
  deltaLeft_inj := fun r ↦ Empty.elim r
  deltaRight_inj := fun _ _ _ h ↦ nomatch h
  deltaRight_none_of_accept := fun _ _ ↦ rfl

/-- Rightward sweep across prefix positions `1, ..., k` of `w` applies `foldl` of `deltaPlus`. -/
theorem runFrom_rightSweep (A : SweepingPermAutomaton α QPlus QMinus) (w : List α)
    (q : QPlus) : ∀ k (hk : k ≤ w.length),
    A.runFrom w ⟨Sum.inl q, ⟨1, by omega⟩⟩ k =
      some ⟨Sum.inl ((w.take k).foldl (fun s a ↦ A.deltaPlus a s) q), ⟨k + 1, by omega⟩⟩ := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [runFrom_zero, List.take_zero, List.foldl_nil]
  | succ k ih =>
    intro hk
    rw [runFrom_succ, ih (by omega), Option.bind_some]
    rw [A.nextConfig_inl_mid w _ ⟨k + 1, by omega⟩ (Nat.succ_ne_zero k) hk]
    have htake : w.take (k + 1) = w.take k ++ [w[k]'(by omega)] :=
      List.take_succ_eq_append_getElem (by omega)
    simp only [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.add_sub_cancel]

/-- Starting from the initial configuration, after `k + 1` steps (`k ≤ w.length`), a 2PerFA is at
position `k + 1` in state `(w.take k).foldl (fun s a ↦ A.deltaPlus a s) A.deltaLeftStart`. -/
theorem runSteps_rightSweep (A : SweepingPermAutomaton α QPlus QMinus) (w : List α)
    (k : ℕ) (hk : k ≤ w.length) :
    A.runSteps w (k + 1) =
      some ⟨Sum.inl ((w.take k).foldl (fun s a ↦ A.deltaPlus a s) A.deltaLeftStart),
        ⟨k + 1, by omega⟩⟩ := by
  have h1 : A.runSteps w 1 = some ⟨Sum.inl A.deltaLeftStart, ⟨1, by omega⟩⟩ := by
    simp only [runSteps_succ, runSteps_zero, Option.bind_some, nextConfig_init]
  have hadd : A.runSteps w (1 + k) =
      some ⟨Sum.inl ((w.take k).foldl (fun s a ↦ A.deltaPlus a s) A.deltaLeftStart),
        ⟨k + 1, by omega⟩⟩ := by
    rw [runSteps_add, h1, Option.bind_some, A.runFrom_rightSweep w A.deltaLeftStart k hk]
  simpa only [Nat.add_comm 1 k] using hadd

/-- Starting from the initial configuration, after `w.length + 1` steps a 2PerFA arrives at `⊣`
in state `w.foldl (fun s a ↦ A.deltaPlus a s) A.deltaLeftStart`. -/
theorem runSteps_first_reach_right (A : SweepingPermAutomaton α QPlus QMinus) (w : List α) :
    A.runSteps w (w.length + 1) =
      some ⟨Sum.inl (w.foldl (fun s a ↦ A.deltaPlus a s) A.deltaLeftStart),
        ⟨w.length + 1, by omega⟩⟩ := by
  simpa only [List.take_length] using A.runSteps_rightSweep w w.length le_rfl

/-- If `δ_⊣` is everywhere undefined on a 2PerFA `A`, then `w ∈ A.accepts` iff the first arrival
state at `⊣` belongs to `A.accept`. -/
private theorem mem_accepts_of_deltaRight_eq_none (A : SweepingPermAutomaton α QPlus QMinus)
    (hR : ∀ q : QPlus, A.deltaRight q = none) (w : List α) :
    w ∈ A.accepts ↔ w.foldl (fun s a ↦ A.deltaPlus a s) A.deltaLeftStart ∈ A.accept := by
  rw [mem_accepts_iff]
  have hreach := A.runSteps_first_reach_right w
  constructor
  · rintro ⟨n, c, hrun, ⟨q, hq, rfl⟩⟩
    rcases le_or_gt n (w.length + 1) with hle | hgt
    · have hne : n = w.length + 1 := by
        by_contra hne
        cases n with
        | zero =>
          rw [runSteps_zero, Option.some.injEq] at hrun
          have hpos := congrArg (fun x ↦ x.pos.val) hrun
          simp only [initConfig] at hpos
          omega
        | succ k =>
          rw [A.runSteps_rightSweep w k (by omega), Option.some.injEq] at hrun
          have hpos := congrArg (fun x ↦ x.pos.val) hrun
          simp only at hpos
          omega
      subst hne
      rw [hreach, Option.some.injEq] at hrun
      have hqEq := Sum.inl.inj (congrArg Config.state hrun)
      exact hqEq ▸ hq
    · obtain ⟨d, rfl⟩ : ∃ d, n = (w.length + 1 + 1) + d := ⟨n - (w.length + 2), by omega⟩
      rw [runSteps_add, runSteps_succ, hreach, Option.bind_some, nextConfig_inl_right, hR] at hrun
      simp only [Option.map_none, Option.bind_none, reduceCtorEq] at hrun
  · intro hacc
    exact ⟨w.length + 1, _, hreach, ⟨_, hacc, rfl⟩⟩

/-- Every 1PerFA `M` recognizes the same language as `ofPermDFA M hM` (`main.tex:257`). -/
theorem accepts_ofPermDFA {σ : Type*} (M : DFA α σ) (hM : IsPermDFA M) :
    (ofPermDFA M hM).accepts = M.accepts := by
  ext w
  rw [mem_accepts_of_deltaRight_eq_none (ofPermDFA M hM) (fun _ ↦ by rfl) w, DFA.mem_accepts]
  have hstep : (fun s a ↦ (ofPermDFA M hM).deltaPlus a s) = M.step := by
    funext s a
    rfl
  change w.foldl (fun s a ↦ (ofPermDFA M hM).deltaPlus a s) M.start ∈ M.accept ↔ M.eval w ∈ M.accept
  rw [hstep]
  rfl

/-- Conversely, a 2PerFA with no left-moving states (`IsEmpty QMinus`) is directly equivalent to a
1PerFA on `QPlus` with initial state `δ_⊢(q_0)` (`main.tex:257`). -/
theorem exists_permDFA_of_isEmpty_QMinus (A : SweepingPermAutomaton α QPlus QMinus)
    [IsEmpty QMinus] :
    ∃ M : DFA α QPlus, IsPermDFA M ∧ M.accepts = A.accepts := by
  let M : DFA α QPlus :=
    { step := fun q a ↦ A.deltaPlus a q
      start := A.deltaLeftStart
      accept := A.accept }
  refine ⟨M, fun a ↦ (A.deltaPlus a).bijective, ?_⟩
  ext w
  have hR : ∀ q : QPlus, A.deltaRight q = none := fun q ↦ by
    cases h : A.deltaRight q with
    | none => rfl
    | some r => exact IsEmpty.elim ‹IsEmpty QMinus› r
  rw [DFA.mem_accepts, A.mem_accepts_of_deltaRight_eq_none hR w]
  rfl

end SweepingPermAutomaton

/-! ### State-complexity functions `G(k, ℓ, m)` and `F(n)` (`main.tex:483, 636-641`) -/

/-- The exact state count `G(k, ℓ, m) = k * C(ℓ, m) * C(k - 1, ℓ - m) * (ℓ - m)!` of the
one-way permutation automaton constructed from a 2PerFA with `|Q_+| = k`, `|Q_-| = ℓ`, and
`|Q_-^×| = m` (`main.tex:455, 640`). -/
@[expose] def G (k l m : ℕ) : ℕ :=
  k * l.choose m * (k - 1).choose (l - m) * (l - m).factorial

/-- Explicit formula for `G(k, ℓ, m)`. -/
theorem G_eq (k l m : ℕ) :
    G k l m = k * l.choose m * (k - 1).choose (l - m) * (l - m).factorial := by
  rfl

/-- Validity predicate for triples `(k, ℓ, m)` partitioning `n` states (`main.tex:483, 651`):
`k + ℓ = n`, `0 < k`, `m ≤ ℓ`, and `ℓ ≤ k - 1 + m` (equivalently `m ≥ ℓ - k + 1`). -/
def IsValidTriple (n k l m : ℕ) : Prop :=
  k + l = n ∧ 0 < k ∧ m ≤ l ∧ l ≤ k - 1 + m

/-- Characterization of `IsValidTriple`. -/
theorem isValidTriple_iff {n k l m : ℕ} :
    IsValidTriple n k l m ↔ k + l = n ∧ 0 < k ∧ m ≤ l ∧ l ≤ k - 1 + m := by
  rfl

/-- The finite set of all valid triples `(k, ℓ, m)` for a fixed total state count `n`. -/
@[expose] def validTriples (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Icc 1 n).biUnion fun k ↦
    (Finset.Icc (n - k + 1 - k) (n - k)).image fun m ↦ (k, n - k, m)

/-- Membership in `validTriples n` coincides with `IsValidTriple n`. -/
theorem mem_validTriples_iff {n k l m : ℕ} :
    (k, l, m) ∈ validTriples n ↔ IsValidTriple n k l m := by
  simp only [validTriples, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Prod.mk.injEq,
    IsValidTriple]
  constructor
  · rintro ⟨k', ⟨hk1, hkn⟩, m', ⟨hm1, hm2⟩, rfl, rfl, rfl⟩
    refine ⟨by omega, by omega, hm2, by omega⟩
  · rintro ⟨hkl, hkpos, hml, hbound⟩
    refine ⟨k, ⟨by omega, by omega⟩, m, ⟨by omega, by omega⟩, rfl, by omega, rfl⟩

/-- `validTriples n` is nonempty whenever `1 ≤ n`. -/
theorem validTriples_nonempty {n : ℕ} (hn : 1 ≤ n) : (validTriples n).Nonempty :=
  ⟨(n, 0, 0), mem_validTriples_iff.mpr ⟨by omega, by omega, le_rfl, by omega⟩⟩

/-- The state-complexity bound `F(n)` for transforming an `n`-state 2PerFA to a 1PerFA
(`main.tex:483, 636`). -/
@[expose] def F (n : ℕ) : ℕ :=
  (validTriples n).sup fun t ↦ G t.1 t.2.1 t.2.2

/-- Every valid triple `(k, ℓ, m)` with `k + ℓ = n` satisfies `G k ℓ m ≤ F n`. -/
theorem G_le_F {n k l m : ℕ} (h : IsValidTriple n k l m) : G k l m ≤ F n :=
  Finset.le_sup (f := fun t : ℕ × ℕ × ℕ ↦ G t.1 t.2.1 t.2.2) (mem_validTriples_iff.mpr h)

/-- Upper bound criterion for `F n`. -/
theorem F_le_iff {n B : ℕ} :
    F n ≤ B ↔ ∀ k l m, IsValidTriple n k l m → G k l m ≤ B := by
  simp only [F, Finset.sup_le_iff, Prod.forall, mem_validTriples_iff]

/-- For every `n ≥ 1`, `F n` is attained by some valid triple `(k, ℓ, m)`. -/
theorem exists_validTriple_eq_F {n : ℕ} (hn : 1 ≤ n) :
    ∃ k l m, IsValidTriple n k l m ∧ G k l m = F n := by
  obtain ⟨⟨k, l, m⟩, hmem, hmax⟩ :=
    Finset.exists_max_image (validTriples n) (fun t ↦ G t.1 t.2.1 t.2.2) (validTriples_nonempty hn)
  have hv : IsValidTriple n k l m := mem_validTriples_iff.mp hmem
  refine ⟨k, l, m, hv, le_antisymm (G_le_F hv) ?_⟩
  exact Finset.sup_le fun t ht ↦ hmax t ht

/-- `G k ℓ m` is positive on every valid triple. -/
theorem G_pos_of_valid {n k l m : ℕ} (h : IsValidTriple n k l m) : 0 < G k l m := by
  rcases h with ⟨_, hkpos, hml, hbound⟩
  rw [G_eq]
  have h1 : 0 < l.choose m := Nat.choose_pos hml
  have h2 : 0 < (k - 1).choose (l - m) := Nat.choose_pos (by omega)
  have h3 : 0 < (l - m).factorial := Nat.factorial_pos _
  positivity

/-- For every `n ≥ 1`, `n ≤ F n`. -/
theorem le_F {n : ℕ} (hn : 1 ≤ n) : n ≤ F n := by
  have hv : IsValidTriple n n 0 0 := ⟨by omega, by omega, le_rfl, by omega⟩
  have hG : G n 0 0 = n := by
    simp only [G_eq, Nat.choose_zero_right, Nat.sub_zero, Nat.factorial_zero, mul_one]
  simpa only [hG] using G_le_F hv

/-- For every `n ≥ 1`, `0 < F n`. -/
theorem F_pos {n : ℕ} (hn : 1 ≤ n) : 0 < F n :=
  lt_of_lt_of_le (by omega) (le_F hn)

/-- Factorial identity for `G(k, ℓ, m)` on valid triples (`main.tex:713`):
`G(k, ℓ, m) * m! * (ℓ - m)! * (k - 1 - (ℓ - m))! = k! * ℓ!`. -/
theorem G_mul_factorials {k l m : ℕ} (hk : 0 < k) (hml : m ≤ l) (hbound : l ≤ k - 1 + m) :
    G k l m * m.factorial * (l - m).factorial * (k - 1 - (l - m)).factorial =
      k.factorial * l.factorial := by
  rw [G_eq]
  have hchoose1 : l.choose m * m.factorial * (l - m).factorial = l.factorial :=
    Nat.choose_mul_factorial_mul_factorial hml
  have hchoose2 : (k - 1).choose (l - m) * (l - m).factorial * (k - 1 - (l - m)).factorial =
      (k - 1).factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have hkfac : k * (k - 1).factorial = k.factorial := by
    cases k with
    | zero => omega
    | succ k' => exact (Nat.factorial_succ k').symm
  calc
    k * l.choose m * (k - 1).choose (l - m) * (l - m).factorial * m.factorial *
        (l - m).factorial * (k - 1 - (l - m)).factorial
      = k * ((k - 1).choose (l - m) * (l - m).factorial * (k - 1 - (l - m)).factorial) *
          (l.choose m * m.factorial * (l - m).factorial) := by ring
    _ = (k * (k - 1).factorial) * l.factorial := by rw [hchoose1, hchoose2]
    _ = k.factorial * l.factorial := by rw [hkfac]

end Papers.arxiv_2309_08723
