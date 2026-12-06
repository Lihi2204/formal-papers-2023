module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Bhaskar, Jane Chandlee, Adam
   Jardine, "Rational functions via recursive schemes", arXiv:2302.03074,
   https://arxiv.org/abs/2302.03074. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.Transducers.Transducer
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Linarith

/-!
# Subsequential Transducers, Rational Functions, and the Elgot–Mezei Theorem

This module defines finite-state string transducers instantiating `Cslib.Automata.Transducer`
and proves the Elgot–Mezei decomposition theorem (Theorem 5, Section 7 of `arXiv:2302.03074`)
unconditionally under standard Lean axioms:

- `LeftSubsequentialTransducer` and `IsLeftSubsequential` (one-way left-to-right deterministic
  transducers with terminal output).
- `RightSubsequentialTransducer` and `IsRightSubsequential` (one-way right-to-left
  deterministic transducers with terminal output) and left-right reversal duality
  (`isRightSubsequential_iff_reverse`).
- `NondetTransducer` and `IsRationalFunction` (one-way nondeterministic finite-state
  transducers with optional `ε`-input transitions computing total functions).
- `elgot_mezei` (Theorem 5): every rational function `f : List β → List α` factors as
  `f = g ∘ h` with `g` left-subsequential, `h` right-subsequential, `h [] = []`, and
  `g [] = f []`.
-/

public section

namespace Papers.arxiv_2302_03074

/-! ## Left- and right-subsequential transducers -/

/-- A one-way left-to-right deterministic finite-state transducer with terminal output
(left-subsequential transducer). -/
@[ext]
structure LeftSubsequentialTransducer (Q : Type*) (β : Type*) (α : Type*) where
  /-- Initial state `q₀`. -/
  start : Q
  /-- Deterministic state transition function `δ : Q × β → Q`. -/
  step : Q → β → Q
  /-- Transition output function `λ : Q × β → α⋆`. -/
  output : Q → β → List α
  /-- Terminal output function `ω : Q → α⋆`. -/
  terminal : Q → List α

namespace LeftSubsequentialTransducer

/-- State reached from `q` after reading `s` from left to right. -/
def runState {Q β α : Type*} (T : LeftSubsequentialTransducer Q β α) : Q → List β → Q
  | q, [] => q
  | q, a :: s => T.runState (T.step q a) s

/-- Output emitted from state `q` on remaining input `s` (including terminal output). -/
def runFrom {Q β α : Type*} (T : LeftSubsequentialTransducer Q β α) : Q → List β → List α
  | q, [] => T.terminal q
  | q, a :: s => T.output q a ++ T.runFrom (T.step q a) s

/-- The total string function computed by a left-subsequential transducer. -/
def eval {Q β α : Type*} (T : LeftSubsequentialTransducer Q β α) (s : List β) : List α :=
  T.runFrom T.start s

theorem runState_nil {Q β α : Type*} (T : LeftSubsequentialTransducer Q β α) (q : Q) :
    T.runState q [] = q := by rfl

theorem runState_cons {Q β α : Type*} (T : LeftSubsequentialTransducer Q β α) (q : Q)
    (a : β) (s : List β) :
    T.runState q (a :: s) = T.runState (T.step q a) s := by rfl

theorem runFrom_nil {Q β α : Type*} (T : LeftSubsequentialTransducer Q β α) (q : Q) :
    T.runFrom q [] = T.terminal q := by rfl

theorem runFrom_cons {Q β α : Type*} (T : LeftSubsequentialTransducer Q β α) (q : Q)
    (a : β) (s : List β) :
    T.runFrom q (a :: s) = T.output q a ++ T.runFrom (T.step q a) s := by rfl

theorem eval_eq_runFrom {Q β α : Type*} (T : LeftSubsequentialTransducer Q β α) (s : List β) :
    T.eval s = T.runFrom T.start s := by rfl

theorem eval_nil {Q β α : Type*} (T : LeftSubsequentialTransducer Q β α) :
    T.eval [] = T.terminal T.start := by rfl

/-- Reindex the state space of a left-subsequential transducer along an equivalence. -/
def reindex {Q Q' β α : Type*} (e : Q ≃ Q') (T : LeftSubsequentialTransducer Q β α) :
    LeftSubsequentialTransducer Q' β α where
  start := e T.start
  step q a := e (T.step (e.symm q) a)
  output q a := T.output (e.symm q) a
  terminal q := T.terminal (e.symm q)

theorem runFrom_reindex {Q Q' β α : Type*} (e : Q ≃ Q')
    (T : LeftSubsequentialTransducer Q β α) (q : Q) (s : List β) :
    (T.reindex e).runFrom (e q) s = T.runFrom q s := by
  induction s generalizing q with
  | nil => simp [runFrom, reindex]
  | cons a s ih =>
      rw [runFrom_cons, runFrom_cons]
      have hs : (T.reindex e).step (e q) a = e (T.step q a) := by
        simp [reindex]
      have ho : (T.reindex e).output (e q) a = T.output q a := by
        simp [reindex]
      rw [hs, ho, ih]

theorem eval_reindex {Q Q' β α : Type*} (e : Q ≃ Q')
    (T : LeftSubsequentialTransducer Q β α) (s : List β) :
    (T.reindex e).eval s = T.eval s :=
  runFrom_reindex e T T.start s

end LeftSubsequentialTransducer

instance instCslibTransducerLeftSubseq.{v, u} {Q : Type v} {β α : Type u} :
    Cslib.Automata.Transducer (LeftSubsequentialTransducer Q β α) β α where
  Translates T xs ys := T.eval xs = ys

/-- A total string function `f : List β → List α` is *left-subsequential* if it is computed
by a finite-state left-subsequential transducer. -/
def IsLeftSubsequential {β α : Type*} (f : List β → List α) : Prop :=
  ∃ (n : ℕ) (T : LeftSubsequentialTransducer (Fin n) β α), ∀ s, T.eval s = f s

theorem isLeftSubsequential_iff {β α : Type*} {f : List β → List α} :
    IsLeftSubsequential f ↔
      ∃ (n : ℕ) (T : LeftSubsequentialTransducer (Fin n) β α), ∀ s, T.eval s = f s := by rfl

theorem isLeftSubsequential_of_finite {Q β α : Type*} [Finite Q]
    (T : LeftSubsequentialTransducer Q β α) {f : List β → List α} (hf : ∀ s, T.eval s = f s) :
    IsLeftSubsequential f := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  exact ⟨n, T.reindex e, fun s ↦ (T.eval_reindex e s).trans (hf s)⟩

/-- A one-way right-to-left deterministic finite-state transducer with terminal output
(right-subsequential transducer). Reading right-to-left, each transition prepends its output
to the suffix output, and `terminal` is prepended once the start of the string is reached. -/
@[ext]
structure RightSubsequentialTransducer (Q : Type*) (β : Type*) (α : Type*) where
  /-- Initial state (at the right end of the input string). -/
  start : Q
  /-- Deterministic state transition function `δ : Q × β → Q` (moving right-to-left). -/
  step : Q → β → Q
  /-- Transition output function `λ : Q × β → α⋆`. -/
  output : Q → β → List α
  /-- Terminal output function `ω : Q → α⋆` (emitted at the left end of the string). -/
  terminal : Q → List α

namespace RightSubsequentialTransducer

/-- Output emitted while scanning `s.reverse` from right to left starting at state `q`. -/
def runRev {Q β α : Type*} (T : RightSubsequentialTransducer Q β α) : Q → List β → List α
  | q, [] => T.terminal q
  | q, a :: rs => T.runRev (T.step q a) rs ++ T.output q a

/-- The total string function computed by a right-subsequential transducer. -/
def eval {Q β α : Type*} (T : RightSubsequentialTransducer Q β α) (s : List β) : List α :=
  T.runRev T.start s.reverse

/-- Convert a right-subsequential transducer into the dual left-subsequential transducer
computing `s ↦ (T.eval s.reverse).reverse`. -/
def toLeftReverse {Q β α : Type*} (T : RightSubsequentialTransducer Q β α) :
    LeftSubsequentialTransducer Q β α where
  start := T.start
  step := T.step
  output q a := (T.output q a).reverse
  terminal q := (T.terminal q).reverse

theorem eval_toLeftReverse {Q β α : Type*} (T : RightSubsequentialTransducer Q β α)
    (s : List β) : T.toLeftReverse.eval s = (T.eval s.reverse).reverse := by
  have haux : ∀ q rs, T.toLeftReverse.runFrom q rs = (T.runRev q rs).reverse := by
    intro q rs
    induction rs generalizing q with
    | nil => rfl
    | cons a rs ih =>
        rw [LeftSubsequentialTransducer.runFrom_cons, runRev, List.reverse_append]
        have hs : T.toLeftReverse.step q a = T.step q a := rfl
        have ho : T.toLeftReverse.output q a = (T.output q a).reverse := rfl
        rw [hs, ho, ih]
  unfold LeftSubsequentialTransducer.eval eval
  rw [List.reverse_reverse]
  exact haux T.start s

/-- Convert a left-subsequential transducer into the dual right-subsequential transducer
computing `s ↦ (T.eval s.reverse).reverse`. -/
def ofLeftReverse {Q β α : Type*} (T : LeftSubsequentialTransducer Q β α) :
    RightSubsequentialTransducer Q β α where
  start := T.start
  step := T.step
  output q a := (T.output q a).reverse
  terminal q := (T.terminal q).reverse

theorem eval_ofLeftReverse {Q β α : Type*} (T : LeftSubsequentialTransducer Q β α)
    (s : List β) : (ofLeftReverse T).eval s = (T.eval s.reverse).reverse := by
  have haux : ∀ q rs, (ofLeftReverse T).runRev q rs = (T.runFrom q rs).reverse := by
    intro q rs
    induction rs generalizing q with
    | nil => rfl
    | cons a rs ih =>
        rw [runRev, LeftSubsequentialTransducer.runFrom_cons, List.reverse_append]
        have hs : (ofLeftReverse T).step q a = T.step q a := rfl
        have ho : (ofLeftReverse T).output q a = (T.output q a).reverse := rfl
        rw [hs, ho, ih]
  exact haux T.start s.reverse

/-- Reindex the state space of a right-subsequential transducer along an equivalence. -/
def reindex {Q Q' β α : Type*} (e : Q ≃ Q') (T : RightSubsequentialTransducer Q β α) :
    RightSubsequentialTransducer Q' β α where
  start := e T.start
  step q a := e (T.step (e.symm q) a)
  output q a := T.output (e.symm q) a
  terminal q := T.terminal (e.symm q)

theorem eval_reindex {Q Q' β α : Type*} (e : Q ≃ Q')
    (T : RightSubsequentialTransducer Q β α) (s : List β) :
    (T.reindex e).eval s = T.eval s := by
  have haux : ∀ q rs, (T.reindex e).runRev (e q) rs = T.runRev q rs := by
    intro q rs
    induction rs generalizing q with
    | nil => simp [runRev, reindex]
    | cons a rs ih =>
        rw [runRev, runRev]
        have hs : (T.reindex e).step (e q) a = e (T.step q a) := by simp [reindex]
        have ho : (T.reindex e).output (e q) a = T.output q a := by simp [reindex]
        rw [hs, ho, ih]
  exact haux T.start s.reverse

end RightSubsequentialTransducer

instance instCslibTransducerRightSubseq.{v, u} {Q : Type v} {β α : Type u} :
    Cslib.Automata.Transducer (RightSubsequentialTransducer Q β α) β α where
  Translates T xs ys := T.eval xs = ys

/-- A total string function `f : List β → List α` is *right-subsequential* if it is computed
by a finite-state right-subsequential transducer. -/
def IsRightSubsequential {β α : Type*} (f : List β → List α) : Prop :=
  ∃ (n : ℕ) (T : RightSubsequentialTransducer (Fin n) β α), ∀ s, T.eval s = f s

theorem isRightSubsequential_of_finite {Q β α : Type*} [Finite Q]
    (T : RightSubsequentialTransducer Q β α) {f : List β → List α} (hf : ∀ s, T.eval s = f s) :
    IsRightSubsequential f := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  exact ⟨n, T.reindex e, fun s ↦ (T.eval_reindex e s).trans (hf s)⟩

/-- Left-right reversal duality between left- and right-subsequential functions. -/
theorem isRightSubsequential_iff_reverse {β α : Type*} (f : List β → List α) :
    IsRightSubsequential f ↔ IsLeftSubsequential (fun s ↦ (f s.reverse).reverse) := by
  constructor
  · rintro ⟨n, T, hT⟩
    refine ⟨n, T.toLeftReverse, fun s ↦ ?_⟩
    rw [T.eval_toLeftReverse, hT]
  · rintro ⟨n, T, hT⟩
    refine ⟨n, RightSubsequentialTransducer.ofLeftReverse T, fun s ↦ ?_⟩
    rw [RightSubsequentialTransducer.eval_ofLeftReverse, hT, List.reverse_reverse,
      List.reverse_reverse]

/-! ## One-way nondeterministic finite-state transducers and rational functions -/

/-- A one-way nondeterministic finite-state transducer (NFT) with finite transition set,
allowing both single-character (`some a`) and `ε`-input (`none`) transitions. -/
@[ext]
structure NondetTransducer (Q : Type*) (β : Type*) (α : Type*) where
  /-- Set of initial states. -/
  start : Set Q
  /-- Set of accepting states. -/
  accept : Set Q
  /-- Finite transition relation `(q₁, input?, output, q₂)`. -/
  trans : Set (Q × Option β × List α × Q)
  /-- Finiteness of the transition relation. -/
  trans_finite : trans.Finite

namespace NondetTransducer

/-- Multi-step run relation `q₁ --(s / w)--> q₂` of a nondeterministic transducer. -/
inductive Run {Q β α : Type*} (T : NondetTransducer Q β α) :
    Q → List β → List α → Q → Prop
  | nil (q : Q) : T.Run q [] [] q
  | eps {q₁ q₂ q₃ : Q} {s : List β} {w₁ w₂ : List α} :
      (q₁, none, w₁, q₂) ∈ T.trans → T.Run q₂ s w₂ q₃ → T.Run q₁ s (w₁ ++ w₂) q₃
  | step {q₁ q₂ q₃ : Q} {a : β} {s : List β} {w₁ w₂ : List α} :
      (q₁, some a, w₁, q₂) ∈ T.trans → T.Run q₂ s w₂ q₃ →
      T.Run q₁ (a :: s) (w₁ ++ w₂) q₃

theorem Run.trans_run {Q β α : Type*} {T : NondetTransducer Q β α}
    {q₁ q₂ q₃ : Q} {s₁ s₂ : List β} {w₁ w₂ : List α}
    (h₁ : T.Run q₁ s₁ w₁ q₂) (h₂ : T.Run q₂ s₂ w₂ q₃) :
    T.Run q₁ (s₁ ++ s₂) (w₁ ++ w₂) q₃ := by
  induction h₁ with
  | nil => simpa using h₂
  | eps ht _ ih =>
      rw [List.append_assoc]
      exact .eps ht (ih h₂)
  | step ht _ ih =>
      rw [List.cons_append, List.append_assoc]
      exact .step ht (ih h₂)

/-- `T` translates `xs` into `ys` iff there is an accepting run from `start` to `accept`. -/
def Translates {Q β α : Type*} (T : NondetTransducer Q β α) (xs : List β) (ys : List α) : Prop :=
  ∃ q₀ ∈ T.start, ∃ qf ∈ T.accept, T.Run q₀ xs ys qf

theorem translates_iff {Q β α : Type*} {T : NondetTransducer Q β α} {xs : List β} {ys : List α} :
    T.Translates xs ys ↔ ∃ q₀ ∈ T.start, ∃ qf ∈ T.accept, T.Run q₀ xs ys qf := by rfl

/-- `T` computes the total function `f` iff `T` is total and functional with output `f`. -/
def Computes {Q β α : Type*} (T : NondetTransducer Q β α) (f : List β → List α) : Prop :=
  ∀ s y, T.Translates s y ↔ y = f s

theorem computes_iff {Q β α : Type*} {T : NondetTransducer Q β α} {f : List β → List α} :
    T.Computes f ↔ ∀ s y, T.Translates s y ↔ y = f s := by rfl

/-- Reindex the state space of a nondeterministic transducer along an equivalence. -/
def reindex {Q Q' β α : Type*} (e : Q ≃ Q') (T : NondetTransducer Q β α) :
    NondetTransducer Q' β α where
  start := e.symm ⁻¹' T.start
  accept := e.symm ⁻¹' T.accept
  trans := (fun t : Q × Option β × List α × Q ↦ (e t.1, t.2.1, t.2.2.1, e t.2.2.2)) '' T.trans
  trans_finite := T.trans_finite.image _

theorem run_reindex_iff {Q Q' β α : Type*} (e : Q ≃ Q') (T : NondetTransducer Q β α)
    {q₁ q₂ : Q} {s : List β} {w : List α} :
    (T.reindex e).Run (e q₁) s w (e q₂) ↔ T.Run q₁ s w q₂ := by
  constructor
  · intro h
    generalize hq₁ : e q₁ = p₁ at h
    generalize hq₂ : e q₂ = p₂ at h
    induction h generalizing q₁ q₂ with
    | nil p =>
        have : q₁ = q₂ := e.injective (hq₁.trans hq₂.symm)
        subst this
        exact .nil q₁
    | eps ht _ ih =>
        rcases ht with ⟨⟨r₁, o, u, r₂⟩, hmem, heq⟩
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨hr₁, ho, hu, hr₂⟩
        subst ho; subst hu
        have hq1r1 : q₁ = r₁ := e.injective (hq₁.trans hr₁.symm)
        subst hq1r1
        exact .eps hmem (ih hr₂ hq₂)
    | step ht _ ih =>
        rcases ht with ⟨⟨r₁, o, u, r₂⟩, hmem, heq⟩
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨hr₁, ho, hu, hr₂⟩
        subst ho; subst hu
        have hq1r1 : q₁ = r₁ := e.injective (hq₁.trans hr₁.symm)
        subst hq1r1
        exact .step hmem (ih hr₂ hq₂)
  · intro h
    induction h with
    | nil q => exact .nil (e q)
    | eps ht _ ih => exact .eps ⟨_, ht, rfl⟩ ih
    | step ht _ ih => exact .step ⟨_, ht, rfl⟩ ih

theorem computes_reindex_iff {Q Q' β α : Type*} (e : Q ≃ Q') (T : NondetTransducer Q β α)
    {f : List β → List α} :
    (T.reindex e).Computes f ↔ T.Computes f := by
  simp only [Computes, Translates]
  constructor
  · intro h s y
    rw [← h s y]
    constructor
    · rintro ⟨q₀, hq₀, qf, hqf, hrun⟩
      refine ⟨e q₀, by simpa [reindex] using hq₀, e qf, by simpa [reindex] using hqf,
        (run_reindex_iff e T).mpr hrun⟩
    · rintro ⟨p₀, hp₀, pf, hpf, hrun⟩
      refine ⟨e.symm p₀, hp₀, e.symm pf, hpf, ?_⟩
      refine (run_reindex_iff e T).mp ?_
      simpa only [Equiv.apply_symm_apply] using hrun
  · intro h s y
    rw [← h s y]
    constructor
    · rintro ⟨p₀, hp₀, pf, hpf, hrun⟩
      refine ⟨e.symm p₀, hp₀, e.symm pf, hpf, ?_⟩
      refine (run_reindex_iff e T).mp ?_
      simpa only [Equiv.apply_symm_apply] using hrun
    · rintro ⟨q₀, hq₀, qf, hqf, hrun⟩
      refine ⟨e q₀, by simpa [reindex] using hq₀, e qf, by simpa [reindex] using hqf,
        (run_reindex_iff e T).mpr hrun⟩

end NondetTransducer

instance instCslibTransducerNondet.{v, u} {Q : Type v} {β α : Type u} :
    Cslib.Automata.Transducer (NondetTransducer Q β α) β α where
  Translates := NondetTransducer.Translates

/-- A total string function `f : List β → List α` is *rational* if it is computed by a
finite-state one-way nondeterministic transducer (Introduction, Section 7). -/
def IsRationalFunction {β α : Type*} (f : List β → List α) : Prop :=
  ∃ (n : ℕ) (T : NondetTransducer (Fin n) β α), T.Computes f

theorem isRationalFunction_iff {β α : Type*} {f : List β → List α} :
    IsRationalFunction f ↔ ∃ (n : ℕ) (T : NondetTransducer (Fin n) β α), T.Computes f := by rfl

theorem isRationalFunction_of_finite {Q β α : Type*} [Finite Q]
    (T : NondetTransducer Q β α) {f : List β → List α} (hf : T.Computes f) :
    IsRationalFunction f := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  exact ⟨n, T.reindex e, (T.computes_reindex_iff e).mpr hf⟩

/-! ## Elgot–Mezei Theorem (Theorem 5, Section 7) -/

/-- Bounded-length `ε`-run relation `q₁ --(ε^k / w)--> q₂` in `T`. -/
private inductive EpsRunK {Q β α : Type*} (T : NondetTransducer Q β α) :
    ℕ → Q → List α → Q → Prop
  | zero (q : Q) : EpsRunK T 0 q [] q
  | step {k : ℕ} {q₁ q₂ q₃ : Q} {w₁ w₂ : List α} :
      (q₁, none, w₁, q₂) ∈ T.trans → EpsRunK T k q₂ w₂ q₃ →
      EpsRunK T (k + 1) q₁ (w₁ ++ w₂) q₃

private theorem epsRunK_to_run {Q β α : Type*} {T : NondetTransducer Q β α}
    {k : ℕ} {q₁ q₂ : Q} {w : List α} (h : EpsRunK T k q₁ w q₂) :
    T.Run q₁ [] w q₂ := by
  induction h with
  | zero q => exact .nil q
  | step ht _ ih => exact .eps ht ih

private theorem run_nil_iff_exists_epsRunK {Q β α : Type*} {T : NondetTransducer Q β α}
    {q₁ q₂ : Q} {w : List α} :
    T.Run q₁ [] w q₂ ↔ ∃ k, EpsRunK T k q₁ w q₂ := by
  constructor
  · intro h
    generalize hs : ([] : List β) = s at h
    induction h with
    | nil q => exact ⟨0, .zero q⟩
    | eps ht _ ih =>
        rcases ih hs with ⟨k, hk⟩
        exact ⟨k + 1, .step ht hk⟩
    | step _ _ _ => cases hs
  · rintro ⟨k, hk⟩
    exact epsRunK_to_run hk

/-- Every `ε`-run of length `k` on a `Fin n` state space can be shortened to an `ε`-run
of length `< n` between the same endpoints (removing `ε`-cycles). -/
private theorem exists_short_epsRunK {n : ℕ} {β α : Type*} {T : NondetTransducer (Fin n) β α}
    {k : ℕ} {q₁ q₂ : Fin n} {w : List α} (h : EpsRunK T k q₁ w q₂) :
    ∃ (k' : ℕ) (w' : List α), k' < n ∧ EpsRunK T k' q₁ w' q₂ := by
  -- Extract the visited state sequence of length `k + 1` and induct on `k`
  have hmain : ∀ k, ∀ {q₁ q₂ : Fin n} {w : List α}, EpsRunK T k q₁ w q₂ →
      ∃ (k' : ℕ) (w' : List α), k' < n ∧ EpsRunK T k' q₁ w' q₂ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro q₁ q₂ w hk
      by_cases hkn : k < n
      · exact ⟨k, w, hkn, hk⟩
      · -- Collect states along the path `f : Fin (k + 1) → Fin n`
        have hstates : ∀ (m : ℕ) {p₁ p₂ : Fin n} {u : List α}, EpsRunK T m p₁ u p₂ →
            ∃ (f : Fin (m + 1) → Fin n), f 0 = p₁ ∧ f ⟨m, Nat.lt_succ_self m⟩ = p₂ ∧
              ∀ (i j : Fin (m + 1)), i.val ≤ j.val →
                ∃ u', EpsRunK T (j.val - i.val) (f i) u' (f j) := by
          intro m
          induction m with
          | zero =>
              intro p₁ p₂ u h0
              cases h0
              refine ⟨fun _ ↦ p₁, rfl, rfl, fun i j hij ↦ ?_⟩
              have hi : i.val = 0 := by omega
              have hj : j.val = 0 := by omega
              rw [hi, hj]
              exact ⟨[], .zero p₁⟩
          | succ m ihm =>
              intro p₁ p₂ u hm
              cases hm with
              | @step _ _ p' _ u₁ u₂ ht hm' =>
                  rcases ihm hm' with ⟨f', hf'0, hf'm, hseg⟩
                  let f : Fin (m + 2) → Fin n := Fin.cons p₁ f'
                  refine ⟨f, rfl, hf'm, fun i j hij ↦ ?_⟩
                  cases i using Fin.cases with
                  | zero =>
                      cases j using Fin.cases with
                      | zero => exact ⟨[], .zero p₁⟩
                      | succ j' =>
                          rcases hseg 0 j' (Nat.zero_le _) with ⟨u', hu'⟩
                          rw [hf'0] at hu'
                          refine ⟨u₁ ++ u', ?_⟩
                          simpa [f] using EpsRunK.step ht hu'
                  | succ i' =>
                      cases j using Fin.cases with
                      | zero => simp at hij
                      | succ j' =>
                          have hle : i'.val ≤ j'.val := Nat.le_of_succ_le_succ hij
                          simpa [f] using hseg i' j' hle
        rcases hstates k hk with ⟨f, hf0, hfk, hseg⟩
        -- By pigeonhole (`Fintype.card (Fin n) = n < k + 1`), two indices have the same state
        have hnotinj : ¬ Function.Injective f := by
          intro hinj
          have hle := Fintype.card_le_of_injective f hinj
          simp only [Fintype.card_fin] at hle
          omega
        rw [Function.Injective] at hnotinj
        push Not at hnotinj
        rcases hnotinj with ⟨i, j, hfij, hne⟩
        -- Ensure `i < j`
        have hex_lt : ∃ (i j : Fin (k + 1)), i.val < j.val ∧ f i = f j := by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · exact ⟨i, j, hlt, hfij⟩
          · exact ⟨j, i, hgt, hfij.symm⟩
        rcases hex_lt with ⟨a, b, hab, hfab⟩
        -- Splice out the cycle `[a, b]` to get a strictly shorter `ε`-run from `q₁` to `q₂`
        rcases hseg 0 a (Nat.zero_le _) with ⟨u₁, hu₁⟩
        rcases hseg b ⟨k, Nat.lt_succ_self k⟩ (Nat.le_of_lt_succ b.isLt) with ⟨u₂, hu₂⟩
        rw [hf0] at hu₁
        rw [hfk, ← hfab] at hu₂
        have hcomp : ∀ {m₁ m₂ : ℕ} {p₁ p₂ p₃ : Fin n} {v₁ v₂ : List α},
            EpsRunK T m₁ p₁ v₁ p₂ → EpsRunK T m₂ p₂ v₂ p₃ →
            EpsRunK T (m₁ + m₂) p₁ (v₁ ++ v₂) p₃ := by
          intro m₁ m₂ p₁ p₂ p₃ v₁ v₂ h₁ h₂
          induction h₁ with
          | zero => simpa using h₂
          | step ht _ ihc =>
              rw [Nat.succ_add, List.append_assoc]
              exact .step ht (ihc h₂)
        have hshort := hcomp hu₁ hu₂
        have hlt_k : a.val - 0 + (k - b.val) < k := by
          have := b.isLt; omega
        exact ih _ hlt_k hshort
  exact hmain k h

/-- Every run on `a :: s` decomposes into an `ε`-run, a `some a` step, and a run on `s`. -/
private theorem run_cons_iff {Q β α : Type*} {T : NondetTransducer Q β α}
    {q₁ q₃ : Q} {a : β} {s : List β} {w : List α} :
    T.Run q₁ (a :: s) w q₃ ↔
      ∃ q₂ q₂' w₁ w₂ w₃, w = w₁ ++ w₂ ++ w₃ ∧
        T.Run q₁ [] w₁ q₂ ∧ (q₂, some a, w₂, q₂') ∈ T.trans ∧ T.Run q₂' s w₃ q₃ := by
  constructor
  · intro h
    generalize hs : a :: s = t at h
    induction h with
    | nil => cases hs
    | @eps p₁ p₂ p₃ t u₁ u₂ ht _ ih =>
        rcases ih hs with ⟨r₂, r₂', w₁, w₂, w₃, rfl, heps, hstep, hrest⟩
        exact ⟨r₂, r₂', u₁ ++ w₁, w₂, w₃, by simp [List.append_assoc], .eps ht heps, hstep, hrest⟩
    | @step p₁ p₂ p₃ a' s' u₁ u₂ ht hrest _ =>
        cases hs
        exact ⟨p₁, p₂, [], u₁, u₂, by simp, .nil p₁, ht, hrest⟩
  · rintro ⟨q₂, q₂', w₁, w₂, w₃, rfl, heps, hstep, hrest⟩
    rw [List.append_assoc]
    have h1 := heps.trans_run (.step hstep hrest)
    simpa using h1

/-- Real-time transition relation obtained by absorbing `< n`-step `ε`-prefixes. -/
private def rtTrans {n : ℕ} {β α : Type*} (T : NondetTransducer (Fin n) β α)
    (q₁ : Fin n) (a : β) (w : List α) (q₃ : Fin n) : Prop :=
  ∃ (k : ℕ) (q₂ : Fin n) (w₁ w₂ : List α), k < n ∧ w = w₁ ++ w₂ ∧
    EpsRunK T k q₁ w₁ q₂ ∧ (q₂, some a, w₂, q₃) ∈ T.trans

/-- Real-time terminal output relation obtained by absorbing `< n`-step `ε`-paths to `accept`. -/
private def rtTerm {n : ℕ} {β α : Type*} (T : NondetTransducer (Fin n) β α)
    (q₁ : Fin n) (w : List α) : Prop :=
  ∃ (k : ℕ) (q₂ : Fin n), k < n ∧ EpsRunK T k q₁ w q₂ ∧ q₂ ∈ T.accept

private theorem rtTrans_to_run {n : ℕ} {β α : Type*} {T : NondetTransducer (Fin n) β α}
    {q₁ q₃ : Fin n} {a : β} {w : List α} (h : rtTrans T q₁ a w q₃) :
    T.Run q₁ [a] w q₃ := by
  rcases h with ⟨_, q₂, w₁, w₂, _, rfl, heps, hstep⟩
  have h1 := (epsRunK_to_run heps).trans_run (.step hstep (.nil q₃))
  simpa using h1

private theorem rtTerm_to_run {n : ℕ} {β α : Type*} {T : NondetTransducer (Fin n) β α}
    {q₁ : Fin n} {w : List α} (h : rtTerm T q₁ w) :
    ∃ qf ∈ T.accept, T.Run q₁ [] w qf := by
  rcases h with ⟨_, q₂, _, heps, hacc⟩
  exact ⟨q₂, hacc, epsRunK_to_run heps⟩

/-- Co-accessibility predicate on suffix `s`: state `q` can finish reading `s` via real-time
steps and reach an accepting state. -/
private def coAcc {n : ℕ} {β α : Type*} (T : NondetTransducer (Fin n) β α) :
    List β → Fin n → Prop
  | [], q => ∃ w, rtTerm T q w
  | a :: s, q => ∃ w q', rtTrans T q a w q' ∧ coAcc T s q'

private theorem coAcc_iff_exists_run {n : ℕ} {β α : Type*} {T : NondetTransducer (Fin n) β α}
    (s : List β) (q : Fin n) :
    coAcc T s q ↔ ∃ w qf, qf ∈ T.accept ∧ T.Run q s w qf := by
  induction s generalizing q with
  | nil =>
      constructor
      · rintro ⟨w, hterm⟩
        rcases rtTerm_to_run hterm with ⟨qf, hacc, hrun⟩
        exact ⟨w, qf, hacc, hrun⟩
      · rintro ⟨w, qf, hacc, hrun⟩
        rcases run_nil_iff_exists_epsRunK.mp hrun with ⟨k, hk⟩
        rcases exists_short_epsRunK hk with ⟨k', w', hlt, hk'⟩
        exact ⟨w', k', qf, hlt, hk', hacc⟩
  | cons a s ih =>
      constructor
      · rintro ⟨w₁, q', htr, hco⟩
        rcases (ih q').mp hco with ⟨w₂, qf, hacc, hrun⟩
        have h1 := (rtTrans_to_run htr).trans_run hrun
        exact ⟨w₁ ++ w₂, qf, hacc, by simpa using h1⟩
      · rintro ⟨w, qf, hacc, hrun⟩
        rcases run_cons_iff.mp hrun with ⟨q₂, q₂', w₁, w₂, w₃, _, heps, hstep, hrest⟩
        rcases run_nil_iff_exists_epsRunK.mp heps with ⟨k, hk⟩
        rcases exists_short_epsRunK hk with ⟨k', w₁', hlt, hk'⟩
        exact ⟨w₁' ++ w₂, q₂', ⟨k', q₂, w₁', w₂, hlt, rfl, hk', hstep⟩,
          (ih q₂').mpr ⟨w₃, qf, hacc, hrest⟩⟩

/-- Elgot–Mezei Theorem (Theorem 5, Section 7): every rational function `f : List β → List α`
decomposes as `f = g ∘ h` where `g` is left-subsequential and `h` is right-subsequential,
over the concrete intermediate alphabet `β × (Fin n → Bool)`, with `h [] = []` and
`g [] = f []`. -/
theorem elgot_mezei {β α : Type*} {f : List β → List α} (hf : IsRationalFunction f) :
    ∃ (n : ℕ) (g : List (β × (Fin n → Bool)) → List α)
      (h : List β → List (β × (Fin n → Bool))),
      IsLeftSubsequential g ∧ IsRightSubsequential h ∧
        (∀ s, g (h s) = f s) ∧ h [] = [] ∧ g [] = f [] := by
  classical
  rcases hf with ⟨n, T, hT⟩
  -- Step 1: Right-subsequential lookahead annotator `h`
  let coStep (R : Fin n → Bool) (a : β) : Fin n → Bool :=
    fun q ↦ decide (∃ w q', rtTrans T q a w q' ∧ R q' = true)
  let initR : Fin n → Bool := fun q ↦ decide (∃ w, rtTerm T q w)
  let Th : RightSubsequentialTransducer (Fin n → Bool) β (β × (Fin n → Bool)) :=
    { start := initR
      step := coStep
      output := fun R a ↦ [(a, R)]
      terminal := fun _ ↦ [] }
  -- Invariant: `coAcc` tracked by `Th` right-to-left
  have hco_eq : ∀ s : List β,
      (s.reverse.foldl coStep initR) = fun q ↦ decide (coAcc T s q) := by
    intro s
    have hrev : ∀ rs : List β,
        (rs.foldl coStep initR) = fun q ↦ decide (coAcc T rs.reverse q) := by
      intro rs
      induction rs using List.reverseRecOn with
      | nil =>
          funext q
          simp [initR, coAcc]
      | append_singleton rs a ih =>
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
          funext q
          simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
            coStep, coAcc, decide_eq_true_eq]
    simpa only [List.reverse_reverse] using hrev s.reverse
  -- Step 2: Left-subsequential deterministic run-picker `g`
  let Tg : LeftSubsequentialTransducer (Option (Fin n)) (β × (Fin n → Bool)) α :=
    { start := none
      step := fun st p ↦
        match st with
        | none =>
            if h : ∃ q₀ w q₁, q₀ ∈ T.start ∧ rtTrans T q₀ p.1 w q₁ ∧ p.2 q₁ = true then
              some h.choose_spec.choose_spec.choose
            else none
        | some q =>
            if h : ∃ w q', rtTrans T q p.1 w q' ∧ p.2 q' = true then
              some h.choose_spec.choose
            else some q
      output := fun st p ↦
        match st with
        | none =>
            if h : ∃ q₀ w q₁, q₀ ∈ T.start ∧ rtTrans T q₀ p.1 w q₁ ∧ p.2 q₁ = true then
              h.choose_spec.choose
            else []
        | some q =>
            if h : ∃ w q', rtTrans T q p.1 w q' ∧ p.2 q' = true then
              h.choose
            else []
      terminal := fun st ↦
        match st with
        | none => f []
        | some q =>
            if h : ∃ w, rtTerm T q w then h.choose else [] }
  -- Helper describing `Th.runRev` explicitly in terms of suffixes
  have hTh_rev : ∀ (R : Fin n → Bool) (rs : List β),
      Th.runRev R rs =
        (List.finRange rs.length).map (fun i ↦
          let k := rs.length - 1 - i.val
          (rs[k]'(by omega), (rs.take k).foldl coStep R)) := by
    intro R rs
    induction rs generalizing R with
    | nil => rfl
    | cons a rs ih =>
        simp only [RightSubsequentialTransducer.runRev, Th, ih]
        refine List.ext_getElem (by simp) ?_
        intro i hi₁ hi₂
        by_cases hlast : i < rs.length
        · rw [List.getElem_append_left (by simp [hlast])]
          simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast,
            List.length_cons, Prod.mk.injEq]
          have hk : rs.length + 1 - 1 - i = (rs.length - 1 - i) + 1 := by omega
          constructor
          · simp only [hk, List.getElem_cons_succ]
          · rw [hk, List.take_succ_cons, List.foldl_cons]
        · have hi_eq : i = rs.length := by simp at hi₂; omega
          rw [List.getElem_append_right (by simp; omega)]
          simp [hi_eq]
  have hTh_cons : ∀ (a : β) (s : List β),
      Th.eval (a :: s) = (a, fun q' ↦ decide (coAcc T s q')) :: Th.eval s := by
    intro a s
    unfold RightSubsequentialTransducer.eval
    rw [List.reverse_cons, hTh_rev, hTh_rev]
    refine List.ext_getElem (by simp) ?_
    intro i hi₁ hi₂
    cases i with
    | zero =>
        simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast,
          List.length_append, List.length_singleton, List.getElem_cons_zero, Prod.mk.injEq]
        have hk : s.reverse.length + 1 - 1 - 0 = s.reverse.length := by omega
        constructor
        · simp only [hk, List.getElem_append_right (le_refl _), Nat.sub_self,
            List.getElem_cons_zero]
        · rw [hk, List.take_left' rfl]
          exact hco_eq s
    | succ j =>
        simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast,
          List.length_append, List.length_singleton, List.getElem_cons_succ, Prod.mk.injEq]
        have hj : j < s.reverse.length := by
          simp only [List.length_cons, List.length_map, List.length_finRange] at hi₂
          omega
        have hk1 : s.reverse.length + 1 - 1 - (j + 1) = s.reverse.length - 1 - j := by omega
        have hk_lt : s.reverse.length - 1 - j < s.reverse.length := by omega
        constructor
        · simp only [hk1, List.getElem_append_left hk_lt]
        · rw [hk1, List.take_append_of_le_length (Nat.le_of_lt hk_lt)]
  -- Helper: from `some q` with `coAcc T s q`, `Tg.runFrom (some q) (Th.eval s)` yields a valid run
  have hTg_from : ∀ (s : List β) (q : Fin n), coAcc T s q →
      ∃ qf ∈ T.accept, T.Run q s (Tg.runFrom (some q) (Th.eval s)) qf := by
    intro s
    induction s with
    | nil =>
        intro q hco
        have hTh_nil : Th.eval [] = [] := rfl
        rw [hTh_nil, LeftSubsequentialTransducer.runFrom_nil]
        have hex : ∃ w, rtTerm T q w := hco
        have hterm : Tg.terminal (some q) = hex.choose := by
          simp only [Tg, hex, ↓reduceDIte]
        rw [hterm]
        exact rtTerm_to_run hex.choose_spec
    | cons a s ih =>
        intro q hco
        rw [hTh_cons a s, LeftSubsequentialTransducer.runFrom_cons]
        have hex : ∃ w q', rtTrans T q a w q' ∧ decide (coAcc T s q') = true := by
          rcases hco with ⟨w, q', htr, hco'⟩
          exact ⟨w, q', htr, decide_eq_true hco'⟩
        have hstep : Tg.step (some q) (a, fun q' ↦ decide (coAcc T s q')) =
            some hex.choose_spec.choose := by
          simp only [Tg, hex, ↓reduceDIte]
        have hout : Tg.output (some q) (a, fun q' ↦ decide (coAcc T s q')) = hex.choose := by
          simp only [Tg, hex, ↓reduceDIte]
        rw [hstep, hout]
        have hspec := hex.choose_spec.choose_spec
        have htr := hspec.1
        have hco' : coAcc T s hex.choose_spec.choose := of_decide_eq_true hspec.2
        rcases ih hex.choose_spec.choose hco' with ⟨qf, hacc, hrun⟩
        refine ⟨qf, hacc, ?_⟩
        have hcomb := (rtTrans_to_run htr).trans_run hrun
        simpa using hcomb
  -- Now prove `Tg.eval (Th.eval s) = f s` for all `s`
  have hcomp : ∀ s, Tg.eval (Th.eval s) = f s := by
    intro s
    cases s with
    | nil =>
        simp [LeftSubsequentialTransducer.eval, RightSubsequentialTransducer.eval,
          RightSubsequentialTransducer.runRev, LeftSubsequentialTransducer.runFrom, Th, Tg]
    | cons a s =>
        -- Since `T` computes `f`, there exists an accepting run on `a :: s`
        have hex_run : T.Translates (a :: s) (f (a :: s)) := (hT (a :: s) (f (a :: s))).mpr rfl
        rcases hex_run with ⟨q₀, hq₀, qf, hqf, hrun⟩
        have hco0 : coAcc T (a :: s) q₀ := (coAcc_iff_exists_run (a :: s) q₀).mpr ⟨_, qf, hqf, hrun⟩
        have hex : ∃ q₀ w q₁, q₀ ∈ T.start ∧ rtTrans T q₀ a w q₁ ∧
            decide (coAcc T s q₁) = true := by
          rcases hco0 with ⟨w, q₁, htr, hco₁⟩
          exact ⟨q₀, w, q₁, hq₀, htr, decide_eq_true hco₁⟩
        unfold LeftSubsequentialTransducer.eval
        rw [hTh_cons a s, LeftSubsequentialTransducer.runFrom_cons]
        have hstep : Tg.step Tg.start (a, fun q' ↦ decide (coAcc T s q')) =
            some hex.choose_spec.choose_spec.choose := by
          simp only [Tg, hex, ↓reduceDIte]
        have hout : Tg.output Tg.start (a, fun q' ↦ decide (coAcc T s q')) =
            hex.choose_spec.choose := by
          simp only [Tg, hex, ↓reduceDIte]
        rw [hstep, hout]
        have hspec := hex.choose_spec.choose_spec.choose_spec
        have hco₁ : coAcc T s hex.choose_spec.choose_spec.choose := of_decide_eq_true hspec.2.2
        rcases hTg_from s hex.choose_spec.choose_spec.choose hco₁ with ⟨qf', hacc', hrun'⟩
        have hfull : T.Run hex.choose (a :: s)
            (hex.choose_spec.choose ++ Tg.runFrom (some hex.choose_spec.choose_spec.choose)
              (Th.eval s)) qf' := by
          have h1 := (rtTrans_to_run hspec.2.1).trans_run hrun'
          simpa using h1
        exact (hT (a :: s) _).mp ⟨hex.choose, hspec.1, qf', hacc', hfull⟩
  exact ⟨n, Tg.eval, Th.eval,
    isLeftSubsequential_of_finite Tg (fun _ ↦ rfl),
    isRightSubsequential_of_finite Th (fun _ ↦ rfl),
    hcomp, rfl, rfl⟩

end Papers.arxiv_2302_03074

end
