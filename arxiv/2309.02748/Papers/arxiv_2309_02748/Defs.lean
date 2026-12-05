module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Galina Jirásková, "Operations on Boolean
   and Alternating Finite Automata", arXiv:2309.02748, https://arxiv.org/abs/2309.02748, DOI:
   https://doi.org/10.4204/EPTCS.386.1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Computability.DFA
public import Mathlib.Computability.NFA
public import Mathlib.Computability.Language
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Computability.MyhillNerode
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Basic

/-!
# Boolean and Alternating Finite Automata: Core Definitions

Core definitions and basic API for Boolean finite automata (BFAs), alternating finite automata
(AFAs), nondeterministic finite automata with multiple or unique initial states (MNFAs and NFAs),
state-complexity measures `bsc` and `asc`, and Example 1 (`main.tex:180-209`, Table `ta2`) from
Galina Jirásková, *Operations on Boolean and Alternating Finite Automata* (`arXiv:2309.02748`).

## Main definitions

* `Papers.arxiv_2309_02748.BFA`: a Boolean finite automaton `(Q, Σ, ·, g_s, F)`.
* `Papers.arxiv_2309_02748.BFA.stepBool`, `BFA.evalBool`, `BFA.accepts`: extended transition
  function on Boolean functions and accepted language.
* `Papers.arxiv_2309_02748.BFA.IsAFA`, `BFA.IsMNFA`, `BFA.IsNFA`, `BFA.IsDFA`: subclasses of
  Boolean finite automata (`main.tex:211-224`).
* `Papers.arxiv_2309_02748.HasBFA`, `HasAFA`, `HasMNFA`, `HasNFA`, `HasDFA`: language
  acceptance predicates with exact state counts.
* `Papers.arxiv_2309_02748.bsc`, `asc`: Boolean and alternating state complexity
  (`main.tex:679-681`).
* `Papers.arxiv_2309_02748.exampleBFA`: the 2-state binary BFA of Example 1 (`main.tex:180-209`).
-/

public section

namespace Papers.arxiv_2309_02748

universe u v w

/-- A Boolean finite automaton (BFA) over input alphabet `α` with state type `σ`
(`main.tex:154-163`). Each pair `(q, a)` maps to a Boolean function `(σ → Bool) → Bool`,
`start` is the initial Boolean function `g_s`, and `accept` is the set of final states `F`. -/
@[ext]
structure BFA (α : Type u) (σ : Type v) where
  /-- Transition function mapping each state and symbol to a Boolean function on states. -/
  step : σ → α → ((σ → Bool) → Bool)
  /-- Initial Boolean function `g_s`. -/
  start : (σ → Bool) → Bool
  /-- Set of accepting (final) states `F`. -/
  accept : Set σ

namespace BFA

variable {α : Type u} {σ : Type v} {τ : Type w}

/-- Single-symbol transition extended to Boolean functions: `(g · a)(u) = g(q ↦ (q · a)(u))`
(`main.tex:170-171`). -/
def stepBool (M : BFA α σ) (g : (σ → Bool) → Bool) (a : α) : (σ → Bool) → Bool :=
  fun u ↦ g (fun q ↦ M.step q a u)

theorem stepBool_apply (M : BFA α σ) (g : (σ → Bool) → Bool) (a : α) (u : σ → Bool) :
    M.stepBool g a u = g (fun q ↦ M.step q a u) := by rfl

/-- Multi-symbol transition extended to `ℬ_n × Σ*`: `g · ε = g` and `g · (w a) = (g · w) · a`
(`main.tex:169-172`). -/
def evalBool (M : BFA α σ) (g : (σ → Bool) → Bool) (w : List α) : (σ → Bool) → Bool :=
  List.foldl M.stepBool g w

@[simp]
theorem evalBool_nil (M : BFA α σ) (g : (σ → Bool) → Bool) :
    M.evalBool g [] = g := by rfl

theorem evalBool_singleton (M : BFA α σ) (g : (σ → Bool) → Bool) (a : α) :
    M.evalBool g [a] = M.stepBool g a := by rfl

@[simp]
theorem evalBool_cons (M : BFA α σ) (g : (σ → Bool) → Bool) (a : α) (w : List α) :
    M.evalBool g (a :: w) = M.evalBool (M.stepBool g a) w := by rfl

@[simp]
theorem evalBool_append_singleton (M : BFA α σ) (g : (σ → Bool) → Bool) (w : List α) (a : α) :
    M.evalBool g (w ++ [a]) = M.stepBool (M.evalBool g w) a := by
  simp only [evalBool, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem evalBool_append (M : BFA α σ) (g : (σ → Bool) → Bool) (x y : List α) :
    M.evalBool g (x ++ y) = M.evalBool (M.evalBool g x) y := by
  exact List.foldl_append

/-- The finality vector `f : σ → Bool` with `f q = true ↔ q ∈ M.accept` (`main.tex:174`). -/
noncomputable def finalVec (M : BFA α σ) : σ → Bool := by
  classical
  exact fun q ↦ decide (q ∈ M.accept)

@[simp]
theorem finalVec_eq_true (M : BFA α σ) (q : σ) :
    M.finalVec q = true ↔ q ∈ M.accept := by
  classical
  simp only [finalVec, decide_eq_true_eq]

@[simp]
theorem finalVec_eq_false (M : BFA α σ) (q : σ) :
    M.finalVec q = false ↔ q ∉ M.accept := by
  classical
  simp only [finalVec, decide_eq_false_iff_not]

/-- Evaluation of the initial Boolean function on a word `w`. -/
def eval (M : BFA α σ) (w : List α) : (σ → Bool) → Bool :=
  M.evalBool M.start w

theorem eval_eq_evalBool (M : BFA α σ) (w : List α) :
    M.eval w = M.evalBool M.start w := by rfl

@[simp]
theorem eval_nil (M : BFA α σ) : M.eval [] = M.start := by rfl

@[simp]
theorem eval_append_singleton (M : BFA α σ) (w : List α) (a : α) :
    M.eval (w ++ [a]) = M.stepBool (M.eval w) a :=
  M.evalBool_append_singleton M.start w a

/-- The language accepted by a BFA `M`: `L(M) = { w ∈ Σ* | (g_s · w)(f) = true }`
(`main.tex:175-177`). -/
def accepts (M : BFA α σ) : Language α :=
  { w | M.eval w M.finalVec = true }

theorem mem_accepts (M : BFA α σ) {w : List α} :
    w ∈ M.accepts ↔ M.eval w M.finalVec = true := by rfl

/-- Reverse transition step on Boolean assignments `u ↦ (q ↦ (q · a)(u))`. -/
def revStep (M : BFA α σ) (u : σ → Bool) (a : α) : σ → Bool :=
  fun q ↦ M.step q a u

theorem revStep_apply (M : BFA α σ) (u : σ → Bool) (a : α) (q : σ) :
    M.revStep u a q = M.step q a u := by rfl

/-- Evaluating `g · w` at `u` equals evaluating `g` at the reversed fold of `revStep` from `u`. -/
theorem evalBool_apply_eq_foldl_revStep (M : BFA α σ) (g : (σ → Bool) → Bool)
    (w : List α) (u : σ → Bool) :
    M.evalBool g w u = g (List.foldl M.revStep u w.reverse) := by
  induction w using List.reverseRecOn generalizing u with
  | nil => simp only [evalBool_nil, List.reverse_nil, List.foldl_nil]
  | append_singleton w a ih =>
    rw [evalBool_append_singleton, stepBool_apply, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.foldl_cons]
    exact ih (M.revStep u a)

/-- Substitution commutes with Boolean connectives: `(f ∘ g) · w = f ∘ (g · w)`. -/
theorem evalBool_comp (M : BFA α σ) (h : Bool → Bool) (g : (σ → Bool) → Bool) (w : List α)
    (u : σ → Bool) :
    M.evalBool (fun v ↦ h (g v)) w u = h (M.evalBool g w u) := by
  rw [evalBool_apply_eq_foldl_revStep, evalBool_apply_eq_foldl_revStep]

/-- Substitution commutes with binary Boolean connectives. -/
theorem evalBool_comp₂ (M : BFA α σ) (op : Bool → Bool → Bool)
    (g₁ g₂ : (σ → Bool) → Bool) (w : List α) (u : σ → Bool) :
    M.evalBool (fun v ↦ op (g₁ v) (g₂ v)) w u = op (M.evalBool g₁ w u) (M.evalBool g₂ w u) := by
  rw [evalBool_apply_eq_foldl_revStep, evalBool_apply_eq_foldl_revStep,
    evalBool_apply_eq_foldl_revStep]

/-- Substitution commutes with disjunction over a set of states. -/
theorem evalBool_exists_iff (M : BFA α σ) (I : Set σ) (g : (σ → Bool) → Bool)
    (hg : ∀ u, g u = true ↔ ∃ q ∈ I, u q = true) (w : List α) (u : σ → Bool) :
    M.evalBool g w u = true ↔ ∃ q ∈ I, M.evalBool (fun v ↦ v q) w u = true := by
  rw [evalBool_apply_eq_foldl_revStep, hg]
  simp only [evalBool_apply_eq_foldl_revStep]

/-- A BFA is alternating (AFA) if its initial function is a projection `g_s(u) = u q₀`
(`main.tex:211-214`). -/
def IsAFA (M : BFA α σ) : Prop :=
  ∃ q₀ : σ, ∀ u, M.start u = u q₀

theorem isAFA_iff (M : BFA α σ) : M.IsAFA ↔ ∃ q₀ : σ, ∀ u, M.start u = u q₀ := by rfl

/-- A BFA is an MNFA (nondeterministic with multiple initial states) if `g_s` and every `q · a`
are disjunctions of state variables (`main.tex:215-219`). -/
def IsMNFA (M : BFA α σ) : Prop :=
  (∃ I : Set σ, ∀ u, M.start u = true ↔ ∃ q ∈ I, u q = true) ∧
  (∀ q a, ∃ S : Set σ, ∀ u, M.step q a u = true ↔ ∃ q' ∈ S, u q' = true)

/-- A BFA is an NFA (unique initial state) if it is an MNFA whose initial function is a projection
(`main.tex:220-221`). -/
def IsNFA (M : BFA α σ) : Prop :=
  M.IsMNFA ∧ M.IsAFA

/-- A BFA is deterministic (DFA) if its initial function and every transition `q · a` are single
state projections (`main.tex:222-223`). -/
def IsDFA (M : BFA α σ) : Prop :=
  M.IsAFA ∧ ∀ q a, ∃ q' : σ, ∀ u, M.step q a u = u q'

theorem IsDFA.isNFA {M : BFA α σ} (h : M.IsDFA) : M.IsNFA := by
  rcases h with ⟨⟨q₀, hq₀⟩, hstep⟩
  refine ⟨⟨⟨{q₀}, fun u ↦ by simp [hq₀]⟩, fun q a ↦ ?_⟩, ⟨q₀, hq₀⟩⟩
  rcases hstep q a with ⟨q', hq'⟩
  exact ⟨{q'}, fun u ↦ by simp [hq']⟩

theorem IsNFA.isAFA {M : BFA α σ} (h : M.IsNFA) : M.IsAFA := h.2

/-- Reindex the state space of a BFA along an equivalence `e : σ ≃ τ`. -/
def reindex (e : σ ≃ τ) (M : BFA α σ) : BFA α τ where
  step q a u := M.step (e.symm q) a (u ∘ e)
  start u := M.start (u ∘ e)
  accept := e '' M.accept

theorem reindex_finalVec (e : σ ≃ τ) (M : BFA α σ) :
    (M.reindex e).finalVec ∘ e = M.finalVec := by
  funext q
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply, finalVec_eq_true, reindex, Set.mem_image]
  exact ⟨fun ⟨q', hq', heq⟩ ↦ e.injective heq ▸ hq', fun hq ↦ ⟨q, hq, rfl⟩⟩

theorem reindex_revStep (e : σ ≃ τ) (M : BFA α σ) (u : τ → Bool) (a : α) :
    (M.reindex e).revStep u a ∘ e = M.revStep (u ∘ e) a := by
  funext q
  simp only [Function.comp_apply, revStep_apply, reindex, Equiv.symm_apply_apply]

theorem reindex_foldl_revStep (e : σ ≃ τ) (M : BFA α σ) (w : List α) (u : τ → Bool) :
    List.foldl (M.reindex e).revStep u w ∘ e = List.foldl M.revStep (u ∘ e) w := by
  induction w generalizing u with
  | nil => rfl
  | cons a w ih =>
    simp only [List.foldl_cons]
    rw [ih, reindex_revStep]

theorem reindex_accepts (e : σ ≃ τ) (M : BFA α σ) :
    (M.reindex e).accepts = M.accepts := by
  ext w
  simp only [mem_accepts, eval, evalBool_apply_eq_foldl_revStep]
  change M.start (List.foldl (M.reindex e).revStep (M.reindex e).finalVec w.reverse ∘ e) = true ↔ _
  rw [reindex_foldl_revStep, reindex_finalVec]

theorem reindex_isAFA (e : σ ≃ τ) {M : BFA α σ} (h : M.IsAFA) :
    (M.reindex e).IsAFA := by
  rcases h with ⟨q₀, hq₀⟩
  refine ⟨e q₀, fun u ↦ ?_⟩
  change M.start (u ∘ e) = u (e q₀)
  exact hq₀ (u ∘ e)

end BFA

/-- Embed a Mathlib `DFA α σ` as a `BFA α σ`. -/
def dfaToBFA {α : Type u} {σ : Type v} (D : DFA α σ) : BFA α σ where
  step q a u := u (D.step q a)
  start u := u D.start
  accept := D.accept

theorem dfaToBFA_isDFA {α : Type u} {σ : Type v} (D : DFA α σ) : (dfaToBFA D).IsDFA :=
  ⟨⟨D.start, fun _ ↦ rfl⟩, fun q a ↦ ⟨D.step q a, fun _ ↦ rfl⟩⟩

theorem dfaToBFA_isAFA {α : Type u} {σ : Type v} (D : DFA α σ) : (dfaToBFA D).IsAFA :=
  (dfaToBFA_isDFA D).1

theorem dfaToBFA_evalBool_proj {α : Type u} {σ : Type v} (D : DFA α σ) (q : σ) (w : List α)
    (u : σ → Bool) :
    (dfaToBFA D).evalBool (fun v ↦ v q) w u = u (D.evalFrom q w) := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    rw [BFA.evalBool_cons, DFA.evalFrom_cons]
    exact ih (D.step q a)

theorem dfaToBFA_accepts {α : Type u} {σ : Type v} (D : DFA α σ) :
    (dfaToBFA D).accepts = D.accepts := by
  ext w
  rw [BFA.mem_accepts, DFA.mem_accepts, BFA.eval]
  change (dfaToBFA D).evalBool (fun v ↦ v D.start) w (dfaToBFA D).finalVec = true ↔ _
  rw [dfaToBFA_evalBool_proj, BFA.finalVec_eq_true]
  rfl

/-- Embed a Mathlib `NFA α σ` (MNFA with arbitrary start set) as a `BFA α σ`. -/
noncomputable def nfaToBFA {α : Type u} {σ : Type v} (N : NFA α σ) : BFA α σ where
  step q a u := by
    classical
    exact decide (∃ q' ∈ N.step q a, u q' = true)
  start u := by
    classical
    exact decide (∃ q ∈ N.start, u q = true)
  accept := N.accept

theorem nfaToBFA_isMNFA {α : Type u} {σ : Type v} (N : NFA α σ) : (nfaToBFA N).IsMNFA := by
  classical
  refine ⟨⟨N.start, fun u ↦ ?_⟩, fun q a ↦ ⟨N.step q a, fun u ↦ ?_⟩⟩
  · simp [nfaToBFA]
  · simp [nfaToBFA]

theorem nfaToBFA_evalBool_proj {α : Type u} {σ : Type v} (N : NFA α σ) (q : σ) (w : List α)
    (u : σ → Bool) :
    (nfaToBFA N).evalBool (fun v ↦ v q) w u = true ↔ ∃ t ∈ N.evalFrom {q} w, u t = true := by
  induction w generalizing q with
  | nil =>
    simp only [BFA.evalBool_nil, NFA.evalFrom_nil, Set.mem_singleton_iff, exists_eq_left]
  | cons a w ih =>
    rw [BFA.evalBool_cons, NFA.evalFrom_cons, NFA.stepSet_singleton]
    have hstep : (nfaToBFA N).stepBool (fun v ↦ v q) a = (nfaToBFA N).step q a := by rfl
    rw [hstep, BFA.evalBool_exists_iff (I := N.step q a) (hg := fun v ↦ by
      classical
      simp [nfaToBFA])]
    constructor
    · rintro ⟨q', hq', h⟩
      rw [ih] at h
      rcases h with ⟨t, ht, hu⟩
      exact ⟨t, NFA.mem_evalFrom_iff_exists.mpr ⟨q', hq', ht⟩, hu⟩
    · rintro ⟨t, ht, hu⟩
      rcases NFA.mem_evalFrom_iff_exists.mp ht with ⟨q', hq', hqt⟩
      exact ⟨q', hq', (ih q').mpr ⟨t, hqt, hu⟩⟩

theorem nfaToBFA_accepts {α : Type u} {σ : Type v} (N : NFA α σ) :
    (nfaToBFA N).accepts = N.accepts := by
  ext w
  rw [BFA.mem_accepts, BFA.eval]
  rw [BFA.evalBool_exists_iff (I := N.start) (g := (nfaToBFA N).start) (hg := fun v ↦ by
    classical
    simp only [nfaToBFA, decide_eq_true_eq]), NFA.mem_accepts]
  constructor
  · rintro ⟨s, hs, h⟩
    rw [nfaToBFA_evalBool_proj] at h
    rcases h with ⟨t, ht, hacc⟩
    rw [BFA.finalVec_eq_true] at hacc
    exact ⟨t, hacc, NFA.mem_evalFrom_iff_exists.mpr ⟨s, hs, ht⟩⟩
  · rintro ⟨t, hacc, ht⟩
    rcases NFA.mem_evalFrom_iff_exists.mp ht with ⟨s, hs, hst⟩
    refine ⟨s, hs, (nfaToBFA_evalBool_proj N s w _).mpr ⟨t, hst, ?_⟩⟩
    exact (BFA.finalVec_eq_true _ t).mpr hacc

/-- Reindex an `NFA α σ` along an equivalence `e : σ ≃ τ`. -/
def nfaReindex {α : Type u} {σ : Type v} {τ : Type w} (e : σ ≃ τ) (N : NFA α σ) : NFA α τ where
  step q a := e '' N.step (e.symm q) a
  start := e '' N.start
  accept := e '' N.accept

theorem nfaReindex_stepSet {α : Type u} {σ : Type v} {τ : Type w} (e : σ ≃ τ) (N : NFA α σ)
    (S : Set σ) (a : α) :
    (nfaReindex e N).stepSet (e '' S) a = e '' N.stepSet S a := by
  ext t
  simp only [NFA.mem_stepSet, nfaReindex, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, q', hq', rfl⟩
    rw [Equiv.symm_apply_apply] at hq'
    exact ⟨q', ⟨s, hs, hq'⟩, rfl⟩
  · rintro ⟨q', ⟨s, hs, hq'⟩, rfl⟩
    exact ⟨e s, ⟨s, hs, rfl⟩, q', by simpa using hq', rfl⟩

theorem nfaReindex_evalFrom {α : Type u} {σ : Type v} {τ : Type w} (e : σ ≃ τ) (N : NFA α σ)
    (S : Set σ) (w : List α) :
    (nfaReindex e N).evalFrom (e '' S) w = e '' N.evalFrom S w := by
  induction w generalizing S with
  | nil => simp only [NFA.evalFrom_nil]
  | cons a w ih =>
    rw [NFA.evalFrom_cons, NFA.evalFrom_cons, nfaReindex_stepSet, ih]

theorem nfaReindex_accepts {α : Type u} {σ : Type v} {τ : Type w} (e : σ ≃ τ) (N : NFA α σ) :
    (nfaReindex e N).accepts = N.accepts := by
  ext w
  rw [NFA.mem_accepts, NFA.mem_accepts]
  have hstart : (nfaReindex e N).start = e '' N.start := by rfl
  have hacc : (nfaReindex e N).accept = e '' N.accept := by rfl
  rw [hstart, hacc, nfaReindex_evalFrom]
  simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, t, ht, heq⟩
    exact ⟨s, hs, e.injective heq ▸ ht⟩
  · rintro ⟨s, hs, ht⟩
    exact ⟨e s, ⟨s, hs, rfl⟩, s, ht, rfl⟩

/-- `N` is an NFA with a unique initial state (`main.tex:220-221`). -/
def NFAHasUniqueStart {α : Type u} {σ : Type v} (N : NFA α σ) : Prop :=
  ∃ q₀ : σ, N.start = {q₀}

theorem nfaHasUniqueStart_iff {α : Type u} {σ : Type v} (N : NFA α σ) :
    NFAHasUniqueStart N ↔ ∃ q₀ : σ, N.start = {q₀} := by rfl

/-- `N` is an MNFA whose reverse is a DFA (`main.tex:233-234, 281-285`): unique final state
and unique predecessor for every state and symbol. -/
def ReverseIsDFA {α : Type u} {σ : Type v} (N : NFA α σ) : Prop :=
  ∃ D : DFA α σ, N.reverse = D.toNFA

theorem reverseIsDFA_iff {α : Type u} {σ : Type v} (N : NFA α σ) :
    ReverseIsDFA N ↔ ∃ D : DFA α σ, N.reverse = D.toNFA := by rfl

/-- Language `L` is accepted by an `n`-state BFA (with nonempty state set, `main.tex:156`). -/
def HasBFA {α : Type u} (L : Language α) (n : ℕ) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (_ : Nonempty σ) (M : BFA α σ),
    Fintype.card σ = n ∧ M.accepts = L

theorem hasBFA_iff {α : Type u} {L : Language α} {n : ℕ} :
    HasBFA L n ↔ ∃ (σ : Type) (_ : Fintype σ) (_ : Nonempty σ) (M : BFA α σ),
      Fintype.card σ = n ∧ M.accepts = L := by rfl

/-- Language `L` is accepted by an `n`-state AFA (`main.tex:211-214`). -/
def HasAFA {α : Type u} (L : Language α) (n : ℕ) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (_ : Nonempty σ) (M : BFA α σ),
    M.IsAFA ∧ Fintype.card σ = n ∧ M.accepts = L

theorem hasAFA_iff {α : Type u} {L : Language α} {n : ℕ} :
    HasAFA L n ↔ ∃ (σ : Type) (_ : Fintype σ) (_ : Nonempty σ) (M : BFA α σ),
      M.IsAFA ∧ Fintype.card σ = n ∧ M.accepts = L := by rfl

/-- Language `L` is accepted by an `n`-state MNFA (`main.tex:215-219`). -/
def HasMNFA {α : Type u} (L : Language α) (n : ℕ) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (_ : Nonempty σ) (N : NFA α σ),
    Fintype.card σ = n ∧ N.accepts = L

theorem hasMNFA_iff {α : Type u} {L : Language α} {n : ℕ} :
    HasMNFA L n ↔ ∃ (σ : Type) (_ : Fintype σ) (_ : Nonempty σ) (N : NFA α σ),
      Fintype.card σ = n ∧ N.accepts = L := by rfl

/-- Language `L` is accepted by an `n`-state NFA with unique initial state (`main.tex:220-221`). -/
def HasNFA {α : Type u} (L : Language α) (n : ℕ) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (_ : Nonempty σ) (N : NFA α σ),
    NFAHasUniqueStart N ∧ Fintype.card σ = n ∧ N.accepts = L

theorem hasNFA_iff {α : Type u} {L : Language α} {n : ℕ} :
    HasNFA L n ↔ ∃ (σ : Type) (_ : Fintype σ) (_ : Nonempty σ) (N : NFA α σ),
      NFAHasUniqueStart N ∧ Fintype.card σ = n ∧ N.accepts = L := by rfl

/-- Language `L` is accepted by an `n`-state DFA (`main.tex:222-223`). -/
def HasDFA {α : Type u} (L : Language α) (n : ℕ) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (_ : Nonempty σ) (D : DFA α σ),
    Fintype.card σ = n ∧ D.accepts = L

theorem hasDFA_iff {α : Type u} {L : Language α} {n : ℕ} :
    HasDFA L n ↔ ∃ (σ : Type) (_ : Fintype σ) (_ : Nonempty σ) (D : DFA α σ),
      Fintype.card σ = n ∧ D.accepts = L := by rfl

/-- Language `L` is accepted by an `n`-state DFA having exactly `f` final states. -/
def HasDFAWithFinal {α : Type u} (L : Language α) (n f : ℕ) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (_ : Nonempty σ) (D : DFA α σ),
    Fintype.card σ = n ∧ Nat.card D.accept = f ∧ D.accepts = L

theorem hasDFAWithFinal_iff {α : Type u} {L : Language α} {n f : ℕ} :
    HasDFAWithFinal L n f ↔ ∃ (σ : Type) (_ : Fintype σ) (_ : Nonempty σ) (D : DFA α σ),
      Fintype.card σ = n ∧ Nat.card D.accept = f ∧ D.accepts = L := by rfl

theorem hasBFA_of_bfa {α : Type u} {σ : Type v} [Fintype σ] [Nonempty σ]
    (M : BFA α σ) : HasBFA M.accepts (Fintype.card σ) := by
  let e := Fintype.equivFin σ
  have : Nonempty (Fin (Fintype.card σ)) := ⟨e (Classical.arbitrary σ)⟩
  exact ⟨Fin (Fintype.card σ), inferInstance, inferInstance, M.reindex e,
    Fintype.card_fin _, M.reindex_accepts e⟩

theorem hasAFA_of_afa {α : Type u} {σ : Type v} [Fintype σ] [Nonempty σ]
    (M : BFA α σ) (h : M.IsAFA) : HasAFA M.accepts (Fintype.card σ) := by
  let e := Fintype.equivFin σ
  have : Nonempty (Fin (Fintype.card σ)) := ⟨e (Classical.arbitrary σ)⟩
  exact ⟨Fin (Fintype.card σ), inferInstance, inferInstance, M.reindex e,
    M.reindex_isAFA e h, Fintype.card_fin _, M.reindex_accepts e⟩

theorem HasAFA.hasBFA {α : Type u} {L : Language α} {n : ℕ} (h : HasAFA L n) : HasBFA L n := by
  rcases h with ⟨σ, _, _, M, _, hc, ha⟩
  exact ⟨σ, inferInstance, inferInstance, M, hc, ha⟩

theorem HasBFA.pos {α : Type u} {L : Language α} {n : ℕ} (h : HasBFA L n) : 1 ≤ n := by
  rcases h with ⟨σ, _, _, _, rfl, _⟩
  exact Fintype.card_pos

theorem HasAFA.pos {α : Type u} {L : Language α} {n : ℕ} (h : HasAFA L n) : 1 ≤ n :=
  h.hasBFA.pos

theorem HasDFA.pos {α : Type u} {L : Language α} {n : ℕ} (h : HasDFA L n) : 1 ≤ n := by
  rcases h with ⟨σ, _, _, _, rfl, _⟩
  exact Fintype.card_pos

theorem HasDFA.hasAFA {α : Type u} {L : Language α} {n : ℕ} (h : HasDFA L n) : HasAFA L n := by
  rcases h with ⟨σ, _, _, D, hc, rfl⟩
  exact ⟨σ, inferInstance, inferInstance, dfaToBFA D, dfaToBFA_isAFA D, hc, dfaToBFA_accepts D⟩

/-- Boolean state complexity `bsc(L)`: minimum number of states in a BFA accepting `L`
(`main.tex:679-680`). -/
noncomputable def bsc {α : Type u} (L : Language α) : ℕ :=
  sInf { n | HasBFA L n }

/-- Alternating state complexity `asc(L)`: minimum number of states in an AFA accepting `L`
(`main.tex:681`). -/
noncomputable def asc {α : Type u} (L : Language α) : ℕ :=
  sInf { n | HasAFA L n }

theorem bsc_le_of_hasBFA {α : Type u} {L : Language α} {n : ℕ} (h : HasBFA L n) :
    bsc L ≤ n :=
  Nat.sInf_le h

theorem asc_le_of_hasAFA {α : Type u} {L : Language α} {n : ℕ} (h : HasAFA L n) :
    asc L ≤ n :=
  Nat.sInf_le h

theorem hasBFA_bsc {α : Type u} {L : Language α} (h : ∃ n, HasBFA L n) :
    HasBFA L (bsc L) :=
  Nat.sInf_mem (s := { n | HasBFA L n }) h

theorem hasAFA_asc {α : Type u} {L : Language α} (h : ∃ n, HasAFA L n) :
    HasAFA L (asc L) :=
  Nat.sInf_mem (s := { n | HasAFA L n }) h

theorem bsc_le_asc {α : Type u} {L : Language α} (h : ∃ n, HasAFA L n) :
    bsc L ≤ asc L :=
  bsc_le_of_hasBFA (hasAFA_asc h).hasBFA

/-! ### Example 1 (`main.tex:180-209`, Table `ta2`) -/

/-- The 2-state binary BFA `A = ({q₁, q₂}, {a, b}, ·, q₁ ∧ q₂, {q₁})` of Example 1
(`main.tex:180-209`, Table `ta2`), using `Bool` for `{a, b}` (`false` = `a`, `true` = `b`) and
`Fin 2` for `{q₁, q₂}` (`0` = `q₁`, `1` = `q₂`). -/
def exampleBFA : BFA Bool (Fin 2) where
  step q sym u :=
    match q, sym with
    | ⟨0, _⟩, false => u 0 || u 1
    | ⟨0, _⟩, true  => u 0
    | ⟨1, _⟩, false => u 1
    | ⟨1, _⟩, true  => u 0 && !u 1
  start u := u 0 && u 1
  accept := {0}

/-- In Example 1 (`main.tex:201-208`), `g_s · ab = (q₁ ∨ (q₁ ∧ ¬q₂)) ∧ (q₁ ∧ ¬q₂)`. -/
theorem exampleBFA_eval_ab (u : Fin 2 → Bool) :
    exampleBFA.eval [false, true] u =
      ((u 0 || (u 0 && !u 1)) && (u 0 && !u 1)) := by rfl

/-- In Example 1 (`main.tex:201-208`), the string `ab` is accepted by `exampleBFA`. -/
theorem exampleBFA_accepts_ab : [false, true] ∈ exampleBFA.accepts := by
  rw [BFA.mem_accepts, exampleBFA_eval_ab]
  have h0 : exampleBFA.finalVec 0 = true := (BFA.finalVec_eq_true _ 0).mpr (by rfl)
  have h1 : exampleBFA.finalVec 1 = false := by
    rw [BFA.finalVec_eq_false]
    change (1 : Fin 2) ∉ ({0} : Set (Fin 2))
    decide
  rw [h0, h1]
  rfl

/-- Non-vacuity witness showing `exampleBFA` also rejects the empty string `[]`. -/
theorem exampleBFA_rejects_nil : [] ∉ exampleBFA.accepts := by
  rw [BFA.mem_accepts, BFA.eval_nil]
  have h0 : exampleBFA.finalVec 0 = true := (BFA.finalVec_eq_true _ 0).mpr (by rfl)
  have h1 : exampleBFA.finalVec 1 = false := by
    rw [BFA.finalVec_eq_false]
    change (1 : Fin 2) ∉ ({0} : Set (Fin 2))
    decide
  change (exampleBFA.finalVec 0 && exampleBFA.finalVec 1) ≠ true
  rw [h0, h1]
  decide

end Papers.arxiv_2309_02748
