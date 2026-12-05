module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, Sonja Linghui Shan, "A
   General Approach to Proving Properties of Fibonacci Representations via Automata Theory",
   arXiv:2309.02765, https://arxiv.org/abs/2309.02765, DOI:
   https://doi.org/10.4204/EPTCS.386.18. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02765.Converter
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Computable Finite Automata Engine

Computable finite DFA and NFA primitives (`CompDFA`, `CompNFA`), bitmask subset determinization,
breadth-first reachability, emptiness decision, `z*`-left-padding closure, and multi-track
leading-zero-column closure used in the proofs of Theorems 1, 3, and 6 of `arXiv:2309.02765`.

## Main definitions

- `Papers.arxiv_2309_02765.CompDFA`, `Papers.arxiv_2309_02765.CompNFA`: computable finite
  automata bridging to Mathlib's `DFA` and `Language.IsRegular`.
- `Papers.arxiv_2309_02765.CompNFA.toCompDFA`: computable bitmask subset determinization.
- `Papers.arxiv_2309_02765.CompNFA.padLeftClosure`,
  `Papers.arxiv_2309_02765.CompDFA.zeroColCloseNFA`: leading-zero padding and stripping
  closures.
- `Papers.arxiv_2309_02765.CompDFA.isNonempty`, `Papers.arxiv_2309_02765.CompNFA.isNonempty`:
  computable emptiness decision procedures.

## Main results

- `Papers.arxiv_2309_02765.CompNFA.lang_toCompDFA`,
  `Papers.arxiv_2309_02765.CompNFA.mem_lang_padLeftClosure_iff`,
  `Papers.arxiv_2309_02765.CompDFA.isNonempty_iff`,
  `Papers.arxiv_2309_02765.CompDFA.mem_lang_zeroColCloseNFA_iff`.
-/

public section

namespace Papers.arxiv_2309_02765

/-! ## Bitmask encoding of subsets of `Fin n` -/

/-- Encode a Boolean predicate `f : Fin n → Bool` as a bitmask in `Fin (2 ^ n)`. -/
@[expose]
def maskOfPred : ∀ {n : ℕ}, (Fin n → Bool) → Fin (2 ^ n)
  | 0, _ => ⟨0, by simp⟩
  | n + 1, f =>
    let rest := maskOfPred (fun i : Fin n ↦ f i.succ)
    ⟨(if f 0 then 1 else 0) + 2 * rest.val, by
      have h := rest.isLt
      have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
      cases f 0 <;> simp <;> omega⟩

/-- Decode bit `i` of a bitmask `m : Fin (2 ^ n)`. -/
@[expose]
def predOfMask {n : ℕ} (m : Fin (2 ^ n)) (i : Fin n) : Bool :=
  m.val.testBit i.val

/-- Round-trip property: decoding `maskOfPred f` recovers `f`. -/
@[simp]
theorem predOfMask_maskOfPred : ∀ {n : ℕ} (f : Fin n → Bool) (i : Fin n),
    predOfMask (maskOfPred f) i = f i
  | 0, _, i => Fin.elim0 i
  | n + 1, f, i => by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · unfold predOfMask maskOfPred
      simp only [Fin.val_zero, Nat.testBit_zero]
      cases hf : f 0 <;> simp
    · unfold predOfMask maskOfPred
      simp only [Fin.val_succ, Nat.testBit_succ]
      have hdiv :
          ((if f 0 then 1 else 0) + 2 * (maskOfPred (fun k : Fin n ↦ f k.succ)).val) / 2 =
          (maskOfPred (fun k : Fin n ↦ f k.succ)).val := by
        cases f 0
        · simp
        · simp; omega
      rw [hdiv]
      exact predOfMask_maskOfPred (fun k : Fin n ↦ f k.succ) j

/-- Two bitmasks representing the same predicate are equal. -/
theorem mask_ext {n : ℕ} {m₁ m₂ : Fin (2 ^ n)}
    (h : ∀ i : Fin n, predOfMask m₁ i = predOfMask m₂ i) : m₁ = m₂ := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · exact h ⟨k, hk⟩
  · have h1 : m₁.val < 2 ^ k := lt_of_lt_of_le m₁.isLt (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : m₂.val < 2 ^ k := lt_of_lt_of_le m₂.isLt (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

/-! ## Computable finite DFAs and NFAs -/

/-- A computable finite deterministic automaton on `Fin numStates`. -/
@[ext]
structure CompDFA (α : Type*) : Type _ where
  /-- Number of states. -/
  numStates : ℕ
  /-- Initial state. -/
  start : Fin numStates
  /-- Transition function. -/
  step : Fin numStates → α → Fin numStates
  /-- Accepting-state indicator. -/
  accept : Fin numStates → Bool

/-- Convert a `CompDFA` into a Mathlib `DFA`. -/
@[expose]
def CompDFA.toDFA {α : Type*} (M : CompDFA α) : DFA α (Fin M.numStates) where
  step := M.step
  start := M.start
  accept := {q | M.accept q = true}

/-- The language accepted by a `CompDFA`. -/
@[expose]
def CompDFA.lang {α : Type*} (M : CompDFA α) : Language α :=
  M.toDFA.accepts

theorem CompDFA.mem_lang_iff {α : Type*} (M : CompDFA α) (w : List α) :
    w ∈ M.lang ↔ M.accept (M.toDFA.eval w) = true := Iff.rfl

theorem CompDFA.mem_lang_nil_iff {α : Type*} (M : CompDFA α) :
    [] ∈ M.lang ↔ M.accept M.start = true := Iff.rfl

theorem CompDFA.eval_eq_evalFrom_start {α : Type*} (M : CompDFA α) (w : List α) :
    M.toDFA.eval w = M.toDFA.evalFrom M.start w := rfl

theorem CompDFA.eval_singleton {α : Type*} (M : CompDFA α) (a : α) :
    M.toDFA.eval [a] = M.step M.start a := rfl

/-- Every `CompDFA` recognizes a regular language in Mathlib's sense. -/
theorem CompDFA.isRegular_lang {α : Type*} (M : CompDFA α) : M.lang.IsRegular :=
  ⟨Fin M.numStates, inferInstance, M.toDFA, rfl⟩

/-- Computably wrap a `DFA α (Fin S)` with decidable acceptance as a `CompDFA α`. -/
@[expose]
def CompDFA.ofFinDFA {α : Type*} {S : ℕ} (M : DFA α (Fin S))
    [DecidablePred (· ∈ M.accept)] : CompDFA α where
  numStates := S
  start := M.start
  step := M.step
  accept q := decide (q ∈ M.accept)

@[simp]
theorem CompDFA.lang_ofFinDFA {α : Type*} {S : ℕ} (M : DFA α (Fin S))
    [DecidablePred (· ∈ M.accept)] : (CompDFA.ofFinDFA M).lang = M.accepts := by
  ext w
  simp [CompDFA.lang, CompDFA.toDFA, CompDFA.ofFinDFA, DFA.mem_accepts]

/-- Convert a `DFA α σ` over an arbitrary `Fintype` `σ` with an explicit equivalence `σ ≃ Fin S`
into a `CompDFA α`. -/
@[expose]
def CompDFA.ofEquiv {α σ : Type*} {S : ℕ} (e : σ ≃ Fin S) (M : DFA α σ)
    [DecidablePred (· ∈ M.accept)] : CompDFA α where
  numStates := S
  start := e M.start
  step q a := e (M.step (e.symm q) a)
  accept q := decide (e.symm q ∈ M.accept)

@[simp]
theorem CompDFA.lang_ofEquiv {α σ : Type*} {S : ℕ} (e : σ ≃ Fin S) (M : DFA α σ)
    [DecidablePred (· ∈ M.accept)] : (CompDFA.ofEquiv e M).lang = M.accepts := by
  have heval : ∀ (s : σ) (w : List α),
      (CompDFA.ofEquiv e M).toDFA.evalFrom (e s) w = e (M.evalFrom s w) := by
    intro s w
    induction w generalizing s with
    | nil => rfl
    | cons a ws ih =>
      change (CompDFA.ofEquiv e M).toDFA.evalFrom (e (M.step (e.symm (e s)) a)) ws =
        e (M.evalFrom (M.step s a) ws)
      rw [Equiv.symm_apply_apply]
      exact ih (M.step s a)
  ext w
  simp only [CompDFA.lang, DFA.mem_accepts, DFA.eval]
  change decide (e.symm ((CompDFA.ofEquiv e M).toDFA.evalFrom (e M.start) w) ∈ M.accept) = true ↔
    M.evalFrom M.start w ∈ M.accept
  rw [heval, Equiv.symm_apply_apply, decide_eq_true_eq]

/-- Complement of a `CompDFA`. -/
@[expose]
def CompDFA.compl {α : Type*} (M : CompDFA α) : CompDFA α where
  numStates := M.numStates
  start := M.start
  step := M.step
  accept q := !M.accept q

@[simp]
theorem CompDFA.lang_compl {α : Type*} (M : CompDFA α) : M.compl.lang = M.langᶜ := by
  have heval : ∀ (s : Fin M.numStates) (w : List α),
      M.compl.toDFA.evalFrom s w = M.toDFA.evalFrom s w := by
    intro s w
    induction w generalizing s with
    | nil => rfl
    | cons a ws ih => exact ih (M.step s a)
  ext w
  simp only [CompDFA.lang, DFA.mem_accepts, DFA.eval]
  change M.compl.accept (M.compl.toDFA.evalFrom M.start w) = true ↔
    ¬ (M.accept (M.toDFA.evalFrom M.start w) = true)
  rw [heval]
  simp [CompDFA.compl]

/-- Pullback of a `CompDFA` along a symbol map `f : α' → α`. -/
@[expose]
def CompDFA.comap {α α' : Type*} (f : α' → α) (M : CompDFA α) : CompDFA α' where
  numStates := M.numStates
  start := M.start
  step q a := M.step q (f a)
  accept := M.accept

@[simp]
theorem CompDFA.mem_lang_comap {α α' : Type*} (f : α' → α) (M : CompDFA α) (w : List α') :
    w ∈ (M.comap f).lang ↔ w.map f ∈ M.lang := by
  have heval : ∀ (s : Fin M.numStates) (xs : List α'),
      (M.comap f).toDFA.evalFrom s xs = M.toDFA.evalFrom s (xs.map f) := by
    intro s xs
    induction xs generalizing s with
    | nil => rfl
    | cons a ws ih => exact ih (M.step s (f a))
  simp only [CompDFA.lang, DFA.mem_accepts, DFA.eval]
  change M.accept ((M.comap f).toDFA.evalFrom M.start w) = true ↔
    M.accept (M.toDFA.evalFrom M.start (w.map f)) = true
  rw [heval]

/-- Product of two `CompDFA`s combining acceptance with a Boolean operator `op`. -/
@[expose]
def CompDFA.prodWith {α : Type*} (op : Bool → Bool → Bool) (M₁ M₂ : CompDFA α) : CompDFA α where
  numStates := M₁.numStates * M₂.numStates
  start := finProdFinEquiv (M₁.start, M₂.start)
  step q a :=
    let p := finProdFinEquiv.symm q
    finProdFinEquiv (M₁.step p.1 a, M₂.step p.2 a)
  accept q :=
    let p := finProdFinEquiv.symm q
    op (M₁.accept p.1) (M₂.accept p.2)

private theorem CompDFA.evalFrom_prodWith {α : Type*} (op : Bool → Bool → Bool)
    (M₁ M₂ : CompDFA α) (q₁ : Fin M₁.numStates) (q₂ : Fin M₂.numStates) (w : List α) :
    (M₁.prodWith op M₂).toDFA.evalFrom (finProdFinEquiv (q₁, q₂)) w =
      finProdFinEquiv (M₁.toDFA.evalFrom q₁ w, M₂.toDFA.evalFrom q₂ w) := by
  induction w generalizing q₁ q₂ with
  | nil => rfl
  | cons a ws ih =>
    change (M₁.prodWith op M₂).toDFA.evalFrom
      (finProdFinEquiv (M₁.step (finProdFinEquiv.symm (finProdFinEquiv (q₁, q₂))).1 a,
        M₂.step (finProdFinEquiv.symm (finProdFinEquiv (q₁, q₂))).2 a)) ws =
      finProdFinEquiv (M₁.toDFA.evalFrom (M₁.step q₁ a) ws, M₂.toDFA.evalFrom (M₂.step q₂ a) ws)
    rw [Equiv.symm_apply_apply]
    exact ih (M₁.step q₁ a) (M₂.step q₂ a)

/-- Intersection of two `CompDFA`s. -/
@[expose]
def CompDFA.inter {α : Type*} (M₁ M₂ : CompDFA α) : CompDFA α :=
  CompDFA.prodWith (· && ·) M₁ M₂

@[simp]
theorem CompDFA.lang_inter {α : Type*} (M₁ M₂ : CompDFA α) :
    (M₁.inter M₂).lang = M₁.lang ⊓ M₂.lang := by
  ext w
  have heval := CompDFA.evalFrom_prodWith (· && ·) M₁ M₂ M₁.start M₂.start w
  change (M₁.prodWith (· && ·) M₂).accept
      ((M₁.prodWith (· && ·) M₂).toDFA.evalFrom (finProdFinEquiv (M₁.start, M₂.start)) w) = true ↔
    M₁.accept (M₁.toDFA.evalFrom M₁.start w) = true ∧
      M₂.accept (M₂.toDFA.evalFrom M₂.start w) = true
  rw [heval]
  simp only [CompDFA.prodWith, Equiv.symm_apply_apply, Bool.and_eq_true]

/-- Union of two `CompDFA`s. -/
@[expose]
def CompDFA.union {α : Type*} (M₁ M₂ : CompDFA α) : CompDFA α :=
  CompDFA.prodWith (· || ·) M₁ M₂

@[simp]
theorem CompDFA.lang_union {α : Type*} (M₁ M₂ : CompDFA α) :
    (M₁.union M₂).lang = M₁.lang + M₂.lang := by
  ext w
  have heval := CompDFA.evalFrom_prodWith (· || ·) M₁ M₂ M₁.start M₂.start w
  change (M₁.prodWith (· || ·) M₂).accept
      ((M₁.prodWith (· || ·) M₂).toDFA.evalFrom (finProdFinEquiv (M₁.start, M₂.start)) w) = true ↔
    M₁.accept (M₁.toDFA.evalFrom M₁.start w) = true ∨
      M₂.accept (M₂.toDFA.evalFrom M₂.start w) = true
  rw [heval]
  simp only [CompDFA.prodWith, Equiv.symm_apply_apply, Bool.or_eq_true]

/-- Constant-true `CompDFA` accepting `⊤`. -/
@[expose]
def CompDFA.top (α : Type*) : CompDFA α where
  numStates := 1
  start := 0
  step _ _ := 0
  accept _ := true

@[simp]
theorem CompDFA.lang_top (α : Type*) : (CompDFA.top α).lang = ⊤ := by
  ext w
  change (CompDFA.top α).accept ((CompDFA.top α).toDFA.eval w) = true ↔ True
  simp [CompDFA.top]

/-- Fold intersection of a list of `CompDFA`s. -/
@[expose]
def CompDFA.iInterList {α : Type*} : List (CompDFA α) → CompDFA α
  | [] => CompDFA.top α
  | M :: Ms => M.inter (CompDFA.iInterList Ms)

theorem CompDFA.mem_iInterList {α : Type*} (Ms : List (CompDFA α)) (w : List α) :
    w ∈ (CompDFA.iInterList Ms).lang ↔ ∀ M ∈ Ms, w ∈ M.lang := by
  induction Ms with
  | nil =>
    simp only [CompDFA.iInterList, CompDFA.lang_top, List.not_mem_nil, false_implies,
      implies_true, iff_true]
    trivial
  | cons M Ms ih =>
    simp [CompDFA.iInterList, ih]

/-- A computable finite nondeterministic automaton on `Fin numStates`. -/
@[ext]
structure CompNFA (α : Type*) : Type _ where
  /-- Number of states. -/
  numStates : ℕ
  /-- Initial-state indicator. -/
  start : Fin numStates → Bool
  /-- Nondeterministic transition relation. -/
  step : Fin numStates → α → Fin numStates → Bool
  /-- Accepting-state indicator. -/
  accept : Fin numStates → Bool

/-- One-step image of a state set under a symbol `a` in a `CompNFA`. -/
@[expose]
def CompNFA.stepPred {α : Type*} (N : CompNFA α) (S : Fin N.numStates → Bool) (a : α) :
    Fin N.numStates → Bool :=
  fun q' ↦ (List.finRange N.numStates).any (fun q ↦ S q && N.step q a q')

/-- Multi-step image of a state set under a word `w` in a `CompNFA`. -/
@[expose]
def CompNFA.evalFrom {α : Type*} (N : CompNFA α) (S : Fin N.numStates → Bool) :
    List α → (Fin N.numStates → Bool)
  | [] => S
  | a :: ws => N.evalFrom (N.stepPred S a) ws

@[simp]
theorem CompNFA.evalFrom_nil {α : Type*} (N : CompNFA α) (S : Fin N.numStates → Bool) :
    N.evalFrom S [] = S := rfl

@[simp]
theorem CompNFA.evalFrom_cons {α : Type*} (N : CompNFA α) (S : Fin N.numStates → Bool)
    (a : α) (ws : List α) :
    N.evalFrom S (a :: ws) = N.evalFrom (N.stepPred S a) ws := rfl

/-- Language accepted by a `CompNFA`. -/
@[expose]
def CompNFA.lang {α : Type*} (N : CompNFA α) : Language α :=
  {w | (List.finRange N.numStates).any (fun q ↦ N.evalFrom N.start w q && N.accept q) = true}

theorem CompNFA.stepPred_eq_true_iff {α : Type*} (N : CompNFA α)
    (S : Fin N.numStates → Bool) (a : α) (q' : Fin N.numStates) :
    N.stepPred S a q' = true ↔ ∃ q, S q = true ∧ N.step q a q' = true := by
  simp [CompNFA.stepPred]

theorem CompNFA.evalFrom_append {α : Type*} (N : CompNFA α) (S : Fin N.numStates → Bool)
    (u v : List α) : N.evalFrom S (u ++ v) = N.evalFrom (N.evalFrom S u) v := by
  induction u generalizing S with
  | nil => rfl
  | cons a us ih => exact ih (N.stepPred S a)

theorem CompNFA.evalFrom_mono {α : Type*} (N : CompNFA α)
    {S₁ S₂ : Fin N.numStates → Bool} (h : ∀ q, S₁ q = true → S₂ q = true) (w : List α) :
    ∀ q, N.evalFrom S₁ w q = true → N.evalFrom S₂ w q = true := by
  induction w generalizing S₁ S₂ with
  | nil => exact h
  | cons a ws ih =>
    apply ih
    intro q' hq'
    rw [CompNFA.stepPred_eq_true_iff] at hq' ⊢
    obtain ⟨q, hq, hstep⟩ := hq'
    exact ⟨q, h q hq, hstep⟩

theorem CompNFA.evalFrom_iff_exists_start {α : Type*} (N : CompNFA α)
    (S : Fin N.numStates → Bool) (w : List α) (q : Fin N.numStates) :
    N.evalFrom S w q = true ↔ ∃ s, S s = true ∧ N.evalFrom (fun x ↦ decide (x = s)) w q = true := by
  induction w generalizing S with
  | nil =>
    simp only [CompNFA.evalFrom, decide_eq_true_eq]
    constructor
    · intro h; exact ⟨q, h, rfl⟩
    · rintro ⟨s, hs, rfl⟩; exact hs
  | cons a ws ih =>
    simp only [CompNFA.evalFrom]
    rw [ih (N.stepPred S a)]
    constructor
    · rintro ⟨q₁, hq₁, hrun⟩
      rw [CompNFA.stepPred_eq_true_iff] at hq₁
      obtain ⟨s, hs, hstep⟩ := hq₁
      refine ⟨s, hs, ?_⟩
      rw [ih]
      refine ⟨q₁, ?_, hrun⟩
      rw [CompNFA.stepPred_eq_true_iff]
      exact ⟨s, by simp, hstep⟩
    · rintro ⟨s, hs, hrun⟩
      rw [ih] at hrun
      obtain ⟨q₁, hq₁, hrun'⟩ := hrun
      rw [CompNFA.stepPred_eq_true_iff] at hq₁
      obtain ⟨s', hs', hstep⟩ := hq₁
      simp only [decide_eq_true_eq] at hs'
      subst hs'
      refine ⟨q₁, ?_, hrun'⟩
      rw [CompNFA.stepPred_eq_true_iff]
      exact ⟨s', hs, hstep⟩

theorem CompNFA.mem_lang_iff {α : Type*} (N : CompNFA α) (w : List α) :
    w ∈ N.lang ↔ ∃ q, N.evalFrom N.start w q = true ∧ N.accept q = true := by
  change (List.finRange N.numStates).any (fun q ↦ N.evalFrom N.start w q && N.accept q) = true ↔ _
  simp

/-- Computable subset construction determinizing a `CompNFA α` into a `CompDFA α`. -/
@[expose]
def CompNFA.toCompDFA {α : Type*} (N : CompNFA α) : CompDFA α where
  numStates := 2 ^ N.numStates
  start := maskOfPred N.start
  step m a := maskOfPred (N.stepPred (predOfMask m) a)
  accept m := (List.finRange N.numStates).any (fun q ↦ predOfMask m q && N.accept q)

private theorem CompNFA.evalFrom_toCompDFA {α : Type*} (N : CompNFA α)
    (m : Fin (2 ^ N.numStates)) (w : List α) :
    ∀ q, predOfMask (N.toCompDFA.toDFA.evalFrom m w) q = N.evalFrom (predOfMask m) w q := by
  induction w generalizing m with
  | nil => intro q; rfl
  | cons a ws ih =>
    intro q
    change predOfMask (N.toCompDFA.toDFA.evalFrom
      (maskOfPred (N.stepPred (predOfMask m) a)) ws) q = _
    rw [ih]
    have hfn : predOfMask (maskOfPred (N.stepPred (predOfMask m) a)) =
        N.stepPred (predOfMask m) a := by
      ext x; exact predOfMask_maskOfPred _ x
    rw [hfn]
    rfl

/-- Exactness of computable subset construction: `N.toCompDFA.lang = N.lang`. -/
@[simp]
theorem CompNFA.lang_toCompDFA {α : Type*} (N : CompNFA α) : N.toCompDFA.lang = N.lang := by
  ext w
  rw [CompNFA.mem_lang_iff]
  change (List.finRange N.numStates).any
      (fun q ↦ predOfMask (N.toCompDFA.toDFA.evalFrom (maskOfPred N.start) w) q &&
        N.accept q) = true ↔ _
  have heq : ∀ q, predOfMask (N.toCompDFA.toDFA.evalFrom (maskOfPred N.start) w) q =
      N.evalFrom N.start w q := by
    intro q
    rw [CompNFA.evalFrom_toCompDFA]
    have hfn : predOfMask (maskOfPred N.start) = N.start := by
      ext x; exact predOfMask_maskOfPred _ x
    rw [hfn]
  simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]
  constructor
  · rintro ⟨q, hq, hacc⟩
    exact ⟨q, (heq q) ▸ hq, hacc⟩
  · rintro ⟨q, hq, hacc⟩
    exact ⟨q, (heq q).symm ▸ hq, hacc⟩

/-! ## Computable reachability, emptiness decision, and zero-padding closure -/

/-- One breadth-first reachability expansion step in a `CompNFA` over a symbol list `alpha`. -/
@[expose]
def CompNFA.reachStep {α : Type*} (N : CompNFA α) (alpha : List α)
    (S : Fin N.numStates → Bool) : Fin N.numStates → Bool :=
  fun q' ↦ S q' || alpha.any (fun a ↦ N.stepPred S a q')

/-- Iterate `reachStep` `k` times from initial state set `S`. -/
@[expose]
def CompNFA.reachIter {α : Type*} (N : CompNFA α) (alpha : List α) :
    ℕ → (Fin N.numStates → Bool) → (Fin N.numStates → Bool)
  | 0, S => S
  | k + 1, S => N.reachIter alpha k (N.reachStep alpha S)

theorem CompNFA.reachStep_mono {α : Type*} (N : CompNFA α) (alpha : List α)
    (S : Fin N.numStates → Bool) (q : Fin N.numStates) (hq : S q = true) :
    N.reachStep alpha S q = true := by
  simp [CompNFA.reachStep, hq]

theorem CompNFA.reachIter_mono_set {α : Type*} (N : CompNFA α) (alpha : List α)
    (k : ℕ) {S₁ S₂ : Fin N.numStates → Bool} (h : ∀ q, S₁ q = true → S₂ q = true) :
    ∀ q, N.reachIter alpha k S₁ q = true → N.reachIter alpha k S₂ q = true := by
  induction k generalizing S₁ S₂ with
  | zero => exact h
  | succ m ih =>
    apply ih
    intro q' hq'
    simp only [CompNFA.reachStep, Bool.or_eq_true, List.any_eq_true,
      CompNFA.stepPred_eq_true_iff] at hq' ⊢
    rcases hq' with h1 | ⟨a, ha, q, hq, hstep⟩
    · exact .inl (h q' h1)
    · exact .inr ⟨a, ha, q, h q hq, hstep⟩

theorem CompNFA.reachIter_le {α : Type*} (N : CompNFA α) (alpha : List α)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (S : Fin N.numStates → Bool) (q : Fin N.numStates)
    (hq : N.reachIter alpha k₁ S q = true) : N.reachIter alpha k₂ S q = true := by
  induction hk with
  | refl => exact hq
  | @step m _ ih =>
    have hstep : ∀ x, S x = true → N.reachStep alpha S x = true := N.reachStep_mono alpha S
    exact N.reachIter_mono_set alpha m hstep q ih

theorem CompNFA.reachIter_iff_exists_word_le {α : Type*} (N : CompNFA α) (alpha : List α)
    (k : ℕ) (S : Fin N.numStates → Bool) (q : Fin N.numStates) :
    N.reachIter alpha k S q = true ↔
      ∃ w : List α, w.length ≤ k ∧ (∀ a ∈ w, a ∈ alpha) ∧ N.evalFrom S w q = true := by
  induction k generalizing S with
  | zero =>
    simp only [CompNFA.reachIter, Nat.le_zero, List.length_eq_zero_iff]
    constructor
    · intro h; exact ⟨[], rfl, by simp, h⟩
    · rintro ⟨w, rfl, _, hw⟩; exact hw
  | succ m ih =>
    simp only [CompNFA.reachIter, ih]
    constructor
    · rintro ⟨w, hlen, hmem, hrun⟩
      rw [CompNFA.evalFrom_iff_exists_start] at hrun
      obtain ⟨s, hs, hrun'⟩ := hrun
      simp only [CompNFA.reachStep, Bool.or_eq_true, List.any_eq_true,
        CompNFA.stepPred_eq_true_iff] at hs
      rcases hs with hs0 | ⟨a, ha, s₀, hs₀, hstep⟩
      · refine ⟨w, by omega, hmem, ?_⟩
        rw [CompNFA.evalFrom_iff_exists_start]
        exact ⟨s, hs0, hrun'⟩
      · refine ⟨a :: w, by simp; omega, ?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact ha
          · exact hmem x hx
        · change N.evalFrom (N.stepPred S a) w q = true
          rw [CompNFA.evalFrom_iff_exists_start]
          exact ⟨s, (CompNFA.stepPred_eq_true_iff N S a s).mpr ⟨s₀, hs₀, hstep⟩, hrun'⟩
    · rintro ⟨w, hlen, hmem, hrun⟩
      cases w with
      | nil =>
        exact ⟨[], by simp, by simp, N.reachStep_mono alpha S q hrun⟩
      | cons a ws =>
        refine ⟨ws, by simp at hlen; omega, fun x hx ↦ hmem x (by simp [hx]), ?_⟩
        have hstep_sub : ∀ x, N.stepPred S a x = true → N.reachStep alpha S x = true := by
          intro x hx
          simp only [CompNFA.reachStep, Bool.or_eq_true, List.any_eq_true]
          exact .inr ⟨a, hmem a (by simp), hx⟩
        exact N.evalFrom_mono hstep_sub ws q hrun

/-- Pigeonhole shortcut lemma: if `N.evalFrom S w q = true`, then some word of length
`< N.numStates` (using only symbols from `w`) also reaches `q` from `S`. -/
theorem CompNFA.exists_short_word_of_evalFrom {α : Type*} (N : CompNFA α)
    (S : Fin N.numStates → Bool) (w : List α) (q : Fin N.numStates)
    (h : N.evalFrom S w q = true) :
    ∃ u : List α, u.length < N.numStates ∧ (∀ a ∈ u, a ∈ w) ∧ N.evalFrom S u q = true := by
  classical
  have hex : ∃ n, ∃ u : List α, u.length = n ∧ (∀ a ∈ u, a ∈ w) ∧ N.evalFrom S u q = true :=
    ⟨w.length, w, rfl, fun _ ha ↦ ha, h⟩
  let m := Nat.find hex
  obtain ⟨u, hulen, humem, hurun⟩ := Nat.find_spec hex
  refine ⟨u, ?_, humem, hurun⟩
  by_contra hge
  push Not at hge
  -- Extract a witness sequence of states `st : Fin (u.length + 1) → Fin N.numStates`.
  have hpath : ∀ (xs : List α) (S₀ : Fin N.numStates → Bool) (qend : Fin N.numStates),
      N.evalFrom S₀ xs qend = true →
      ∃ st : Fin (xs.length + 1) → Fin N.numStates,
        S₀ (st 0) = true ∧ st ⟨xs.length, by omega⟩ = qend ∧
        ∀ i : Fin xs.length, N.step (st i.castSucc) xs[i] (st i.succ) = true := by
    intro xs
    induction xs with
    | nil =>
      intro S₀ qend h0
      exact ⟨fun _ ↦ qend, h0, rfl, fun i ↦ Fin.elim0 i⟩
    | cons a ys ihy =>
      intro S₀ qend h0
      obtain ⟨st, hst0, hstend, hststep⟩ := ihy (N.stepPred S₀ a) qend h0
      rw [CompNFA.stepPred_eq_true_iff] at hst0
      obtain ⟨s₀, hs₀, hstep0⟩ := hst0
      refine ⟨Fin.cons s₀ st, hs₀, hstend, fun i ↦ ?_⟩
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simpa using hstep0
      · simpa using hststep j
  obtain ⟨st, hst0, hstend, hststep⟩ := hpath u S q hurun
  -- Apply pigeonhole on the first `N.numStates + 1` positions of `st`.
  have hcard : Fintype.card (Fin N.numStates) < Fintype.card (Fin (N.numStates + 1)) := by simp
  let f : Fin (N.numStates + 1) → Fin N.numStates :=
    fun i ↦ st ⟨i.val, by omega⟩
  obtain ⟨i, j, hij_ne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  wlog hij : i.val < j.val generalizing i j
  · exact this j i hij_ne.symm hfeq.symm (by omega)
  -- Splice out `u[i..j)` to obtain a strictly shorter word `u'`.
  let u' := u.take i.val ++ u.drop j.val
  have hu'_len : u'.length < m := by
    have h1 : (u.take i.val).length = i.val := List.length_take_of_le (by omega)
    have h2 : (u.drop j.val).length = u.length - j.val := List.length_drop
    simp only [u', List.length_append, h1, h2]
    omega
  have hu'_mem : ∀ a ∈ u', a ∈ w := by
    intro a ha
    simp only [u', List.mem_append] at ha
    rcases ha with h1 | h2
    · exact humem a (List.mem_of_mem_take h1)
    · exact humem a (List.mem_of_mem_drop h2)
  -- Helper: any slice `u[a..b)` moves from `st a` to `st b`.
  have hslice : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b ≤ u.length) (S₀ : Fin N.numStates → Bool),
      S₀ (st ⟨a, by omega⟩) = true →
      N.evalFrom S₀ ((u.drop a).take (b - a)) (st ⟨b, by omega⟩) = true := by
    intro a b hab hb
    induction k : b - a generalizing a b with
    | zero =>
      have : a = b := by omega
      subst this
      intro S₀ hS₀
      simpa [CompNFA.evalFrom] using hS₀
    | succ d ihd =>
      intro S₀ hS₀
      have halt : a < u.length := by omega
      have htake : (u.drop a).take (d + 1) = u[a] :: (u.drop (a + 1)).take d := by
        rw [List.drop_eq_getElem_cons halt, List.take_succ_cons]
      rw [htake]
      change N.evalFrom (N.stepPred S₀ u[a]) ((u.drop (a + 1)).take d) (st ⟨b, by omega⟩) = true
      have hnext : N.stepPred S₀ u[a] (st ⟨a + 1, by omega⟩) = true := by
        rw [CompNFA.stepPred_eq_true_iff]
        exact ⟨st ⟨a, by omega⟩, hS₀, hststep ⟨a, halt⟩⟩
      have := ihd (a + 1) b (by omega) hb (by omega) (N.stepPred S₀ u[a]) hnext
      simpa [show b - (a + 1) = d by omega] using this
  have hrun1 : N.evalFrom S (u.take i.val) (st ⟨i.val, by omega⟩) = true := by
    have := hslice 0 i.val (Nat.zero_le _) (by omega) S hst0
    simpa using this
  have hrun1' : N.evalFrom S (u.take i.val) (st ⟨j.val, by omega⟩) = true := by
    have : st ⟨i.val, by omega⟩ = st ⟨j.val, by omega⟩ := hfeq
    rwa [← this]
  have hrun2 : N.evalFrom S u' q = true := by
    simp only [u', CompNFA.evalFrom_append]
    have := hslice j.val u.length (by omega) le_rfl (N.evalFrom S (u.take i.val)) hrun1'
    rw [hstend] at this
    have hdrop : (u.drop j.val).take (u.length - j.val) = u.drop j.val := by
      rw [List.take_of_length_le (by simp)]
    rwa [hdrop] at this
  exact Nat.find_min hex hu'_len ⟨u', rfl, hu'_mem, hrun2⟩

/-- Computable `z*`-left-padding closure of a `CompNFA`: replaces `N.start` with all states
reachable from `N.start` by zero or more copies of `z`. -/
@[expose]
def CompNFA.padLeftClosure {α : Type*} (z : α) (N : CompNFA α) : CompNFA α where
  numStates := N.numStates
  start := N.reachIter [z] N.numStates N.start
  step := N.step
  accept := N.accept

private theorem CompNFA.evalFrom_padLeftClosure {α : Type*} (z : α) (N : CompNFA α)
    (S : Fin N.numStates → Bool) (w : List α) :
    (N.padLeftClosure z).evalFrom S w = N.evalFrom S w := by
  induction w generalizing S with
  | nil => rfl
  | cons a ws ih => exact ih (N.stepPred S a)

/-- Exactness of `padLeftClosure`: accepts `w` iff `replicate m z ++ w ∈ N.lang` for some `m`. -/
theorem CompNFA.mem_lang_padLeftClosure_iff {α : Type*} (z : α) (N : CompNFA α) (w : List α) :
    w ∈ (N.padLeftClosure z).lang ↔ ∃ m : ℕ, List.replicate m z ++ w ∈ N.lang := by
  simp only [CompNFA.mem_lang_iff]
  change (∃ q : Fin N.numStates,
      (N.padLeftClosure z).evalFrom (N.reachIter [z] N.numStates N.start) w q = true ∧
      N.accept q = true) ↔
    ∃ m : ℕ, ∃ q : Fin N.numStates,
      N.evalFrom N.start (List.replicate m z ++ w) q = true ∧ N.accept q = true
  simp_rw [CompNFA.evalFrom_padLeftClosure]
  constructor
  · rintro ⟨q, hrun, hacc⟩
    rw [CompNFA.evalFrom_iff_exists_start] at hrun
    obtain ⟨s, hs, hrun'⟩ := hrun
    rw [CompNFA.reachIter_iff_exists_word_le] at hs
    obtain ⟨u, _, hu_mem, hus⟩ := hs
    have hu_eq : u = List.replicate u.length z := by
      apply List.eq_replicate_iff.mpr
      exact ⟨rfl, fun a ha ↦ by simpa using hu_mem a ha⟩
    refine ⟨u.length, q, ?_, hacc⟩
    rw [CompNFA.evalFrom_append, ← hu_eq]
    rw [CompNFA.evalFrom_iff_exists_start]
    exact ⟨s, hus, hrun'⟩
  · rintro ⟨m, q, hrun, hacc⟩
    rw [CompNFA.evalFrom_append, CompNFA.evalFrom_iff_exists_start] at hrun
    obtain ⟨s, hs, hrun'⟩ := hrun
    obtain ⟨u, hulen, humem, hus⟩ :=
      N.exists_short_word_of_evalFrom N.start (List.replicate m z) s hs
    have hs_reach : N.reachIter [z] N.numStates N.start s = true := by
      rw [CompNFA.reachIter_iff_exists_word_le]
      refine ⟨u, by omega, fun a ha ↦ ?_, hus⟩
      have := List.eq_of_mem_replicate (humem a ha)
      simp [this]
    refine ⟨q, ?_, hacc⟩
    rw [CompNFA.evalFrom_iff_exists_start]
    exact ⟨s, hs_reach, hrun'⟩

/-- Convert a `CompDFA α` into a `CompNFA α` with identical language. -/
@[expose]
def CompDFA.toCompNFA {α : Type*} (M : CompDFA α) : CompNFA α where
  numStates := M.numStates
  start q := decide (q = M.start)
  step q a q' := decide (M.step q a = q')
  accept := M.accept

theorem CompDFA.evalFrom_toCompNFA {α : Type*} (M : CompDFA α) (s : Fin M.numStates) (w : List α) :
    ∀ q : Fin M.numStates,
      M.toCompNFA.evalFrom (fun x : Fin M.numStates ↦ decide (x = s)) w q =
        decide (M.toDFA.evalFrom s w = q) := by
  induction w generalizing s with
  | nil =>
    intro q
    change decide (q = s) = decide (s = q)
    exact decide_eq_decide.mpr eq_comm
  | cons a ws ih =>
    intro q
    change M.toCompNFA.evalFrom
      (M.toCompNFA.stepPred (fun x : Fin M.numStates ↦ decide (x = s)) a) ws q =
      decide (M.toDFA.evalFrom (M.step s a) ws = q)
    have hstep : M.toCompNFA.stepPred (fun x : Fin M.numStates ↦ decide (x = s)) a =
        fun x : Fin M.numStates ↦ decide (x = M.step s a) := by
      refine funext fun (x : Fin M.toCompNFA.numStates) ↦ ?_
      apply Bool.eq_iff_iff.mpr
      let s' : Fin M.toCompNFA.numStates := s
      let t' : Fin M.toCompNFA.numStates := M.step s a
      have hsp := CompNFA.stepPred_eq_true_iff M.toCompNFA
        (fun y : Fin M.toCompNFA.numStates ↦ decide (y = s')) a x
      change M.toCompNFA.stepPred (fun y : Fin M.toCompNFA.numStates ↦ decide (y = s')) a x =
        true ↔ decide (x = t') = true
      rw [hsp]
      constructor
      · rintro ⟨y, hy, hst⟩
        simp only [decide_eq_true_eq] at hy
        subst hy
        change decide (t' = x) = true at hst
        simp only [decide_eq_true_eq] at hst
        exact decide_eq_true hst.symm
      · intro hx
        simp only [decide_eq_true_eq] at hx
        refine ⟨s', decide_eq_true rfl, ?_⟩
        change decide (t' = x) = true
        exact decide_eq_true hx.symm
    rw [hstep]
    exact ih (M.step s a) q

@[simp]
theorem CompDFA.lang_toCompNFA {α : Type*} (M : CompDFA α) : M.toCompNFA.lang = M.lang := by
  ext w
  rw [CompNFA.mem_lang_iff]
  change (∃ q : Fin M.numStates,
      M.toCompNFA.evalFrom (fun x : Fin M.numStates ↦ decide (x = M.start)) w q = true ∧
      M.accept q = true) ↔ M.accept (M.toDFA.evalFrom M.start w) = true
  constructor
  · rintro ⟨q, hq, hacc⟩
    rw [CompDFA.evalFrom_toCompNFA, decide_eq_true_eq] at hq
    rwa [hq]
  · intro hacc
    exact ⟨M.toDFA.evalFrom M.start w, by rw [CompDFA.evalFrom_toCompNFA]; simp, hacc⟩

/-- Computable non-emptiness test for a `CompNFA` over a complete alphabet list `alpha`. -/
@[expose]
def CompNFA.isNonempty {α : Type*} (alpha : List α) (N : CompNFA α) : Bool :=
  let reach := N.reachIter alpha N.numStates N.start
  (List.finRange N.numStates).any (fun q ↦ reach q && N.accept q)

/-- Exactness of `CompNFA.isNonempty`: decides whether `N.lang` is nonempty. -/
theorem CompNFA.isNonempty_iff {α : Type*} {alpha : List α} (halpha : ∀ a : α, a ∈ alpha)
    (N : CompNFA α) : N.isNonempty alpha = true ↔ ∃ w : List α, w ∈ N.lang := by
  simp only [CompNFA.isNonempty, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    CompNFA.reachIter_iff_exists_word_le, CompNFA.mem_lang_iff]
  constructor
  · rintro ⟨q, ⟨w, _, _, hrun⟩, hacc⟩
    exact ⟨w, q, hrun, hacc⟩
  · rintro ⟨w, q, hrun, hacc⟩
    obtain ⟨u, hulen, _, hurun⟩ := N.exists_short_word_of_evalFrom N.start w q hrun
    exact ⟨q, ⟨u, by omega, fun a _ ↦ halpha a, hurun⟩, hacc⟩

/-- Computable non-emptiness test for a `CompDFA` over a complete alphabet list `alpha`. -/
@[expose]
def CompDFA.isNonempty {α : Type*} (alpha : List α) (M : CompDFA α) : Bool :=
  M.toCompNFA.isNonempty alpha

/-- Exactness of `CompDFA.isNonempty`: decides whether `M.lang` is nonempty. -/
theorem CompDFA.isNonempty_iff {α : Type*} {alpha : List α} (halpha : ∀ a : α, a ∈ alpha)
    (M : CompDFA α) : M.isNonempty alpha = true ↔ ∃ w : List α, w ∈ M.lang := by
  rw [CompDFA.isNonempty, CompNFA.isNonempty_iff halpha, CompDFA.lang_toCompNFA]

/-! ## Leading-zero stripping & padding closure for multi-track automata -/

/-- Strip leading all-zero columns from a tuple word over `Fin m → Bool`. -/
@[expose]
def stripAllZeroCols {m : ℕ} : List (Fin m → Bool) → List (Fin m → Bool)
  | [] => []
  | c :: ws => if c = (fun _ ↦ false) then stripAllZeroCols ws else c :: ws

@[simp]
theorem stripAllZeroCols_nil {m : ℕ} : stripAllZeroCols (m := m) [] = [] := rfl

@[simp]
theorem stripAllZeroCols_cons_zero {m : ℕ} (ws : List (Fin m → Bool)) :
    stripAllZeroCols ((fun _ : Fin m ↦ false) :: ws) = stripAllZeroCols ws := by
  simp [stripAllZeroCols]

theorem stripAllZeroCols_cons_ne {m : ℕ} {c : Fin m → Bool} (hc : c ≠ fun _ ↦ false)
    (ws : List (Fin m → Bool)) : stripAllZeroCols (c :: ws) = c :: ws := by
  simp [stripAllZeroCols, hc]

theorem stripAllZeroCols_replicate_append {m : ℕ} (k : ℕ) (ws : List (Fin m → Bool)) :
    stripAllZeroCols (List.replicate k (fun _ ↦ false) ++ ws) = stripAllZeroCols ws := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, stripAllZeroCols_cons_zero, ih]

theorem exists_replicate_zero_append_stripAllZeroCols {m : ℕ} (w : List (Fin m → Bool)) :
    ∃ k : ℕ, w = List.replicate k (fun _ ↦ false) ++ stripAllZeroCols w := by
  induction w with
  | nil => exact ⟨0, rfl⟩
  | cons c ws ih =>
    by_cases hc : c = fun _ ↦ false
    · subst hc
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, by
        rw [List.replicate_succ, List.cons_append, stripAllZeroCols_cons_zero, ← hk]⟩
    · exact ⟨0, by simp [stripAllZeroCols_cons_ne hc]⟩

theorem stripLeadingZeros_map_stripAllZeroCols {m : ℕ} (w : List (Fin m → Bool)) (r : Fin m) :
    stripLeadingZeros ((stripAllZeroCols w).map (· r)) = stripLeadingZeros (w.map (· r)) := by
  induction w with
  | nil => rfl
  | cons c ws ih =>
    by_cases hc : c = fun _ ↦ false
    · subst hc; simp [ih]
    · simp [stripAllZeroCols_cons_ne hc]

/-- Two multi-track binary words agree on every track up to leading zeros iff their
`stripAllZeroCols` are identical. -/
theorem stripAllZeroCols_eq_iff {m : ℕ} (u v : List (Fin m → Bool)) :
    stripAllZeroCols u = stripAllZeroCols v ↔
      ∀ r : Fin m, EqualUpToLeadingZeros (u.map (· r)) (v.map (· r)) := by
  constructor
  · intro h r
    rw [equalUpToLeadingZeros_iff_strip_eq, ← stripLeadingZeros_map_stripAllZeroCols u r,
      ← stripLeadingZeros_map_stripAllZeroCols v r, h]
  · intro h
    have h' : ∀ r : Fin m,
        EqualUpToLeadingZeros ((stripAllZeroCols u).map (· r))
          ((stripAllZeroCols v).map (· r)) := by
      intro r
      rw [equalUpToLeadingZeros_iff_strip_eq, stripLeadingZeros_map_stripAllZeroCols,
        stripLeadingZeros_map_stripAllZeroCols]
      exact (equalUpToLeadingZeros_iff_strip_eq _ _).mp (h r)
    have hhead : ∀ w : List (Fin m → Bool),
        stripAllZeroCols w = [] ∨ ∃ c ws, stripAllZeroCols w = c :: ws ∧ c ≠ fun _ ↦ false := by
      intro w
      induction w with
      | nil => exact .inl rfl
      | cons c ws ih =>
        by_cases hc : c = fun _ ↦ false
        · subst hc; simpa using ih
        · exact .inr ⟨c, ws, stripAllZeroCols_cons_ne hc ws, hc⟩
    have hlen : (stripAllZeroCols u).length = (stripAllZeroCols v).length := by
      rcases hhead u with hu | ⟨cu, us, hu, hcu⟩ <;> rcases hhead v with hv | ⟨cv, vs, hv, hcv⟩
      · rw [hu, hv]
      · exfalso
        have ⟨r, hr⟩ : ∃ r, cv r = true := by
          by_contra hall
          push Not at hall
          apply hcv
          ext r
          cases hvr : cv r
          · rfl
          · exact False.elim (hall r hvr)
        have hEq := h' r
        rw [hu, hv, equalUpToLeadingZeros_iff_strip_eq] at hEq
        simp [hr] at hEq
      · exfalso
        have ⟨r, hr⟩ : ∃ r, cu r = true := by
          by_contra hall
          push Not at hall
          apply hcu
          ext r
          cases hur : cu r
          · rfl
          · exact False.elim (hall r hur)
        have hEq := h' r
        rw [hu, hv, equalUpToLeadingZeros_iff_strip_eq] at hEq
        simp [hr] at hEq
      · -- Both nonempty; pick a coordinate `r` where `cu r = true` and one where `cv r = true`.
        have hle1 : (stripAllZeroCols u).length ≤ (stripAllZeroCols v).length := by
          have ⟨r, hr⟩ : ∃ r, cu r = true := by
            by_contra hall; push Not at hall; apply hcu; ext r
            cases h0 : cu r
            · rfl
            · exact False.elim (hall r h0)
          have hEq := h' r
          rw [hu, equalUpToLeadingZeros_iff_strip_eq] at hEq
          simp only [List.map_cons, hr, stripLeadingZeros_cons_true] at hEq
          have hl := length_stripLeadingZeros_le ((stripAllZeroCols v).map (· r))
          rw [← hEq] at hl
          simpa [hu] using hl
        have hle2 : (stripAllZeroCols v).length ≤ (stripAllZeroCols u).length := by
          have ⟨r, hr⟩ : ∃ r, cv r = true := by
            by_contra hall; push Not at hall; apply hcv; ext r
            cases h0 : cv r
            · rfl
            · exact False.elim (hall r h0)
          have hEq := h' r
          rw [hv, equalUpToLeadingZeros_iff_strip_eq] at hEq
          simp only [List.map_cons, hr, stripLeadingZeros_cons_true] at hEq
          have hl := length_stripLeadingZeros_le ((stripAllZeroCols u).map (· r))
          rw [hEq] at hl
          simpa [hv] using hl
        omega
    apply List.ext_getElem hlen
    intro i hi1 hi2
    ext r
    have hEq := (equalUpToLeadingZeros_iff_eq_of_length_eq (by simp [hlen])).mp (h' r)
    have hget := congrArg (fun l : List Bool ↦ l[i]?) hEq
    simpa [List.getElem?_eq_getElem, hi1, hi2] using hget

/-- Given a `CompDFA (Fin m → Bool)`, construct a `CompNFA (Fin m → Bool)` whose language is the
closure of `M.lang` under arbitrary addition and removal of leading all-zero columns. -/
@[expose]
def CompDFA.zeroColCloseNFA {m : ℕ} (M : CompDFA (Fin m → Bool)) : CompNFA (Fin m → Bool) :=
  let S0 := M.toCompNFA.reachIter [fun _ ↦ false] M.numStates M.toCompNFA.start
  let accEmpty := (List.finRange M.numStates).any (fun q ↦ S0 q && M.accept q)
  { numStates := M.numStates + 1
    start := fun q ↦ decide (q.val = M.numStates)
    step := fun q c q' ↦
      if hq : q.val = M.numStates then
        if c = fun _ ↦ false then
          decide (q'.val = M.numStates)
        else
          if hq' : q'.val < M.numStates then
            (List.finRange M.numStates).any (fun s ↦ S0 s && decide (M.step s c = ⟨q'.val, hq'⟩))
          else
            false
      else
        if hq' : q'.val < M.numStates then
          decide (M.step ⟨q.val, by omega⟩ c = ⟨q'.val, hq'⟩)
        else
          false
    accept := fun q ↦
      if hq : q.val < M.numStates then M.accept ⟨q.val, hq⟩ else accEmpty }

/-- Exactness of `zeroColCloseNFA`: accepts `u` iff some `w' ∈ M.lang` has the same
`stripAllZeroCols` as `u`. -/
theorem CompDFA.mem_lang_zeroColCloseNFA_iff {m : ℕ} (M : CompDFA (Fin m → Bool))
    (u : List (Fin m → Bool)) :
    u ∈ M.zeroColCloseNFA.lang ↔ ∃ w' ∈ M.lang, stripAllZeroCols w' = stripAllZeroCols u := by
  let z : Fin m → Bool := fun _ ↦ false
  let N := M.toCompNFA
  let S0 : Fin M.numStates → Bool := N.reachIter [z] M.numStates N.start
  have hS0 : ∀ s : Fin M.numStates,
      S0 s = true ↔ ∃ p : ℕ, M.toDFA.eval (List.replicate p z) = s := by
    intro s
    have hiter := N.reachIter_iff_exists_word_le [z] M.numStates N.start s
    change S0 s = true ↔ _
    rw [show S0 s = N.reachIter [z] M.numStates N.start s from rfl, hiter]
    constructor
    · rintro ⟨v, _, hv, hrun⟩
      have hveq : v = List.replicate v.length z :=
        List.eq_replicate_iff.mpr ⟨rfl, fun a ha ↦ by simpa using hv a ha⟩
      rw [hveq] at hrun
      have hrun' := CompDFA.evalFrom_toCompNFA M M.start (List.replicate v.length z) s
      change M.toCompNFA.evalFrom M.toCompNFA.start (List.replicate v.length z) s = true at hrun
      rw [show M.toCompNFA.start = (fun x : Fin M.numStates ↦ decide (x = M.start)) from rfl,
        hrun', decide_eq_true_eq] at hrun
      exact ⟨v.length, hrun⟩
    · rintro ⟨p, hp⟩
      have hrun : N.evalFrom N.start (List.replicate p z) s = true := by
        change M.toCompNFA.evalFrom (fun x : Fin M.numStates ↦ decide (x = M.start))
          (List.replicate p z) s = true
        rw [CompDFA.evalFrom_toCompNFA, decide_eq_true_eq]
        exact hp
      obtain ⟨v, hvlen, hvmem, hvrun⟩ :=
        N.exists_short_word_of_evalFrom N.start (List.replicate p z) s hrun
      have hNnum : N.numStates = M.numStates := rfl
      refine ⟨v, by omega, fun a ha ↦ ?_, hvrun⟩
      simp [List.eq_of_mem_replicate (hvmem a ha)]
  let Z := M.zeroColCloseNFA
  let embed (s : Fin M.numStates) : Fin Z.numStates := ⟨s.val, Nat.lt_succ_of_lt s.isLt⟩
  -- Helper: from any embedded state `embed s`, `Z` tracks `M` deterministically.
  have hrun_some : ∀ (ws : List (Fin m → Bool)) (s : Fin M.numStates)
      (q : Fin Z.numStates),
      Z.evalFrom (fun x : Fin Z.numStates ↦ decide (x = embed s)) ws q = true ↔
        q = embed (M.toDFA.evalFrom s ws) := by
    intro ws
    induction ws with
    | nil =>
      intro s q
      change decide (q = embed s) = true ↔ q = embed s
      simp
    | cons a vs ih =>
      intro s q
      change Z.evalFrom (Z.stepPred (fun x : Fin Z.numStates ↦ decide (x = embed s)) a)
          vs q = true ↔ q = embed (M.toDFA.evalFrom (M.step s a) vs)
      have hstep : Z.stepPred (fun x : Fin Z.numStates ↦ decide (x = embed s)) a =
          fun x : Fin Z.numStates ↦ decide (x = embed (M.step s a)) := by
        ext x
        apply Bool.eq_iff_iff.mpr
        rw [CompNFA.stepPred_eq_true_iff]
        constructor
        · rintro ⟨y, hy, hst⟩
          simp only [decide_eq_true_eq] at hy
          subst hy
          simp only [Z, CompDFA.zeroColCloseNFA, embed, show s.val ≠ M.numStates by omega,
            ↓reduceDIte] at hst
          split_ifs at hst with hx
          · simp only [decide_eq_true_eq] at hst
            exact decide_eq_true (Fin.ext (by simpa using congrArg Fin.val hst.symm))
        · intro hx
          simp only [decide_eq_true_eq] at hx
          subst hx
          refine ⟨embed s, decide_eq_true rfl, ?_⟩
          simp [Z, CompDFA.zeroColCloseNFA, embed, show s.val ≠ M.numStates by omega]
      rw [hstep]
      exact ih (M.step s a) q
  -- Helper: leading all-zero columns keep `Z` in its initial state.
  have hrun_zeros : ∀ k : ℕ, Z.evalFrom Z.start (List.replicate k z) = Z.start := by
    intro k
    induction k with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ]
      change Z.evalFrom (Z.stepPred Z.start z) (List.replicate n z) = Z.start
      have hst : Z.stepPred Z.start z = Z.start := by
        ext q
        apply Bool.eq_iff_iff.mpr
        rw [CompNFA.stepPred_eq_true_iff]
        constructor
        · rintro ⟨y, hy, hstep⟩
          change decide (y.val = M.numStates) = true at hy
          rw [decide_eq_true_eq] at hy
          change (if hq : y.val = M.numStates then
            if z = fun _ ↦ false then decide (q.val = M.numStates) else _ else _) = true at hstep
          simp only [hy, ↓reduceDIte, show z = fun _ ↦ false from rfl, ↓reduceIte,
            decide_eq_true_eq] at hstep
          exact decide_eq_true hstep
        · intro hq
          change decide (q.val = M.numStates) = true at hq
          rw [decide_eq_true_eq] at hq
          refine ⟨⟨M.numStates, Nat.lt_succ_self _⟩, decide_eq_true rfl, ?_⟩
          change (if _ : M.numStates = M.numStates then
            if z = fun _ ↦ false then decide (q.val = M.numStates) else _ else _) = true
          simp [z, hq]
      rw [hst]
      exact ih
  obtain ⟨k, hku⟩ := exists_replicate_zero_append_stripAllZeroCols u
  change u ∈ Z.lang ↔ _
  rw [CompNFA.mem_lang_iff]
  conv_lhs => rw [hku, CompNFA.evalFrom_append, hrun_zeros k]
  cases hs : stripAllZeroCols u with
  | nil =>
    change (∃ q : Fin (M.numStates + 1),
        decide (q.val = M.numStates) = true ∧ Z.accept q = true) ↔ _
    constructor
    · rintro ⟨q, hq, hacc⟩
      rw [decide_eq_true_eq] at hq
      have hnotlt : ¬ q.val < M.numStates := by omega
      simp only [Z, CompDFA.zeroColCloseNFA, hnotlt, ↓reduceDIte, List.any_eq_true,
        List.mem_finRange, true_and, Bool.and_eq_true] at hacc
      obtain ⟨s, hs0, hsacc⟩ := hacc
      obtain ⟨p, hp⟩ := (hS0 s).mp hs0
      refine ⟨List.replicate p z, ?_, ?_⟩
      · change M.accept (M.toDFA.eval (List.replicate p z)) = true
        rw [hp]
        exact hsacc
      · simpa [z] using stripAllZeroCols_replicate_append p ([] : List (Fin m → Bool))
    · rintro ⟨w', hw', hstrip⟩
      obtain ⟨p, hp⟩ := exists_replicate_zero_append_stripAllZeroCols w'
      rw [hstrip, List.append_nil] at hp
      subst hp
      refine ⟨⟨M.numStates, Nat.lt_succ_self _⟩, decide_eq_true rfl, ?_⟩
      simp only [Z, CompDFA.zeroColCloseNFA, lt_irrefl, ↓reduceDIte, List.any_eq_true,
        List.mem_finRange, true_and, Bool.and_eq_true]
      refine ⟨M.toDFA.eval (List.replicate p z), (hS0 _).mpr ⟨p, rfl⟩, ?_⟩
      exact hw'
  | cons c vs =>
    have hstrip_idem : ∀ xs : List (Fin m → Bool),
        stripAllZeroCols (stripAllZeroCols xs) = stripAllZeroCols xs := by
      intro xs
      induction xs with
      | nil => rfl
      | cons a as iha =>
        by_cases ha : a = z
        · subst ha; simpa [z] using iha
        · simp [stripAllZeroCols_cons_ne ha]
    have hc : c ≠ z := by
      have hidem := hstrip_idem u
      rw [hs] at hidem
      intro hcz
      subst hcz
      rw [stripAllZeroCols_cons_zero] at hidem
      have hlen := congrArg List.length hidem
      have hle : (stripAllZeroCols vs).length ≤ vs.length := by
        obtain ⟨k', hk'⟩ := exists_replicate_zero_append_stripAllZeroCols vs
        conv_rhs => rw [hk']
        simp
      simp at hlen
      omega
    have hc' : c ≠ (fun _ ↦ false) := hc
    simp only [CompNFA.evalFrom]
    have hstep_c : ∀ q : Fin Z.numStates,
        Z.stepPred Z.start c q = true ↔
        ∃ hq : q.val < M.numStates, ∃ s : Fin M.numStates,
          S0 s = true ∧ M.step s c = ⟨q.val, hq⟩ := by
      intro q
      rw [CompNFA.stepPred_eq_true_iff]
      constructor
      · rintro ⟨y, hy, hst⟩
        change decide (y.val = M.numStates) = true at hy
        rw [decide_eq_true_eq] at hy
        simp only [Z, CompDFA.zeroColCloseNFA, hy, ↓reduceDIte, hc', ↓reduceIte] at hst
        split_ifs at hst with hq
        simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
          decide_eq_true_eq] at hst
        exact ⟨hq, hst⟩
      · rintro ⟨hq, s, hs0, hstep⟩
        refine ⟨⟨M.numStates, Nat.lt_succ_self _⟩, decide_eq_true rfl, ?_⟩
        simp only [Z, CompDFA.zeroColCloseNFA, ↓reduceDIte, hc', ↓reduceIte, hq, List.any_eq_true,
          List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨s, hs0, hstep⟩
    constructor
    · rintro ⟨qend, hrun0, hacc⟩
      rw [CompNFA.evalFrom_iff_exists_start] at hrun0
      obtain ⟨q₁, hq₁, hrun⟩ := hrun0
      obtain ⟨hq₁lt, s, hs0, hstep⟩ := (hstep_c q₁).mp hq₁
      have hq₁eq : q₁ = embed (M.step s c) := Fin.ext (by simp [embed, hstep])
      rw [hq₁eq, hrun_some vs (M.step s c) qend] at hrun
      subst hrun
      simp only [Z, CompDFA.zeroColCloseNFA, embed, Fin.isLt, ↓reduceDIte] at hacc
      obtain ⟨p, hp⟩ := (hS0 s).mp hs0
      refine ⟨List.replicate p z ++ (c :: vs), ?_, ?_⟩
      · change M.accept (M.toDFA.eval (List.replicate p z ++ (c :: vs))) = true
        rw [DFA.eval, DFA.evalFrom_of_append]
        change M.accept (M.toDFA.evalFrom (M.toDFA.eval (List.replicate p z)) (c :: vs)) = true
        rw [hp, DFA.evalFrom_cons]
        exact hacc
      · rw [stripAllZeroCols_replicate_append, stripAllZeroCols_cons_ne hc]
    · rintro ⟨w', hw', hstrip⟩
      obtain ⟨p, hp⟩ := exists_replicate_zero_append_stripAllZeroCols w'
      rw [hstrip] at hp
      subst hp
      let s := M.toDFA.eval (List.replicate p z)
      let q₁ := embed (M.step s c)
      let qend := embed (M.toDFA.evalFrom (M.step s c) vs)
      refine ⟨qend, ?_, ?_⟩
      · rw [CompNFA.evalFrom_iff_exists_start]
        refine ⟨q₁, (hstep_c q₁).mpr ⟨(M.step s c).isLt, s, (hS0 s).mpr ⟨p, rfl⟩, rfl⟩, ?_⟩
        exact (hrun_some vs (M.step s c) qend).mpr rfl
      · simp only [Z, CompDFA.zeroColCloseNFA, qend, embed, Fin.isLt, ↓reduceDIte]
        have heval : M.toDFA.eval (List.replicate p z ++ (c :: vs)) =
            M.toDFA.evalFrom (M.step s c) vs := by
          rw [DFA.eval, DFA.evalFrom_of_append]
          change M.toDFA.evalFrom s (c :: vs) = _
          rw [DFA.evalFrom_cons]
          rfl
        change M.accept (M.toDFA.eval (List.replicate p z ++ (c :: vs))) = true at hw'
        rwa [heval] at hw'

end Papers.arxiv_2309_02765
