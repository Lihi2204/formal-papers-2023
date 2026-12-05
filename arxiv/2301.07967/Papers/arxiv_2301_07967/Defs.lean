module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lara Bargmann, Heike Wehrheim, "View-Based
   Axiomatic Reasoning for PSO (Extended Version)", arXiv:2301.07967,
   https://arxiv.org/abs/2301.07967. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Domain
public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.Simulation
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Logic.Relation

import Mathlib.Data.List.Pairwise
import Mathlib.Data.Set.Finite.Basic

/-!
# Core Definitions for View-Based Axiomatic Reasoning for PSO

This module defines the program syntax, local and combined operational semantics, general
thread-indexed transition systems, weakest liberal preconditions (`wlp`), view-preserving
simulations (`β`), view-based assertions, the axiom hierarchy (`Core`, `SharedVars`,
`MsgPassing`, `Fences`), forward/backward simulations, and the architectural PSO and Prophetic PSO
(PPSO) memory-model transition systems from Sections 2–4 of Lara Bargmann and Heike Wehrheim,
*View-Based Axiomatic Reasoning for PSO (Extended Version)* (`arXiv:2301.07967`).

## Main definitions

- `Act`, `ActExt`, `Rhs`, `BasicCom`, `Com`, `LocalStep`, `ParStep`, `CombinedStep`:
  concurrent program syntax and operational semantics (Sections 2.1 and 2.3; Figure 1).
- `TransitionSystem`: thread-indexed transition system over `Cslib.LTS` with traces and
  trace equivalence (Sections 3 and 4).
- `wlp`, `dis`, `relImage`: weakest liberal precondition transformer and properties (Figure 5).
- `IsVpsCandidate`, `vps`, `BetaStable`, `impossibleVal`, `definiteVal`, `maxView`,
  `syncedVal`, `condObs`: view-preserving simulation and view-based assertions
  (Definitions `def:beta`, `def:assertions`, and Section 5).
- `SatisfiesCore`, `SatisfiesSharedVars`, `SatisfiesMsgPassing`, `SatisfiesFences`:
  the axiomatic hierarchy (Figures 6–8, Section 3).
- `IsForwardSimulation`, `IsBackwardSimulation`: forward and backward simulations
  (Definitions `def:fsim` and `def:bsim`), building on `Cslib.LTS.IsSimulation`.
- `PSOState`, `PSOStep`, `tsPSO`, `PPState`, `PPStep`, `tsPP`, `PPWellFormed`, `tsPPWf`,
  `maxTS`, `vmaxPP`, `interfPPLiteral`, `interfPP`: PSO and Prophetic PSO transition systems
  and parameter instantiations (Sections 2.2 and 4; Figures 3, 8, 9).
-/

public section

namespace Papers.arxiv_2301_07967

universe u v w z

/-! ### Program Syntax, Actions, and Local Semantics (Section 2.1) -/

/-- Memory-visible actions `Act` (Section 2.1, `main.tex:158`): reads `rd(x, r, v)`,
writes `wr(x, v)`, and fences `fence`. -/
inductive Act (VarG : Type u) (VarL : Type v) (Val : Type w) : Type (max u v w) where
  /-- Read value `v` of global variable `x` into local register `r`. -/
  | rd (x : VarG) (r : VarL) (v : Val)
  /-- Write value `v` to global variable `x`. -/
  | wr (x : VarG) (v : Val)
  /-- Memory fence action. -/
  | fence
  deriving DecidableEq

/-- Extended actions `Act_ext = Act ∪ {r := v, τ}` (Section 2.1, `main.tex:159`). -/
inductive ActExt (VarG : Type u) (VarL : Type v) (Val : Type w) : Type (max u v w) where
  /-- A global memory action in `Act`. -/
  | mem (a : Act VarG VarL Val)
  /-- A direct local register assignment `r := v`. -/
  | loc (r : VarL) (v : Val)
  /-- Silent action `τ`. -/
  | tau
  deriving DecidableEq

namespace Act

variable {VarG : Type u} {VarL : Type v} {Val : Type w}

/-- Global variable accessed by an action, or `none` for `fence` (`var(a)`, `main.tex:159`). -/
def var : Act VarG VarL Val → Option VarG
  | .rd x _ _ => some x
  | .wr x _ => some x
  | .fence => none

@[simp] theorem var_rd (x : VarG) (r : VarL) (v : Val) :
    (Act.rd x r v).var = some x := by rfl

@[simp] theorem var_wr (x : VarG) (v : Val) :
    (Act.wr x v : Act VarG VarL Val).var = some x := by rfl

@[simp] theorem var_fence :
    (Act.fence : Act VarG VarL Val).var = none := by rfl

/-- Value read by a read action, or `none` (`⊥`) otherwise (`rdval(a)`, `main.tex:159`). -/
def rdval : Act VarG VarL Val → Option Val
  | .rd _ _ v => some v
  | .wr _ _ => none
  | .fence => none

@[simp] theorem rdval_rd (x : VarG) (r : VarL) (v : Val) :
    (Act.rd x r v).rdval = some v := by rfl

@[simp] theorem rdval_wr (x : VarG) (v : Val) :
    (Act.wr x v : Act VarG VarL Val).rdval = none := by rfl

@[simp] theorem rdval_fence :
    (Act.fence : Act VarG VarL Val).rdval = none := by rfl

/-- Value written by a write action, or `none` (`⊥`) otherwise (`wrval(a)`, `main.tex:159`). -/
def wrval : Act VarG VarL Val → Option Val
  | .rd _ _ _ => none
  | .wr _ v => some v
  | .fence => none

@[simp] theorem wrval_rd (x : VarG) (r : VarL) (v : Val) :
    (Act.rd x r v).wrval = none := by rfl

@[simp] theorem wrval_wr (x : VarG) (v : Val) :
    (Act.wr x v : Act VarG VarL Val).wrval = some v := by rfl

@[simp] theorem wrval_fence :
    (Act.fence : Act VarG VarL Val).wrval = none := by rfl

/-- Predicate characterizing read actions `Rd` (`main.tex:159`). -/
def isRd (a : Act VarG VarL Val) : Prop :=
  a.wrval = none ∧ a.rdval ≠ none

theorem isRd_iff (a : Act VarG VarL Val) :
    a.isRd ↔ ∃ x r v, a = .rd x r v := by
  cases a <;> simp [isRd]

@[simp] theorem isRd_rd (x : VarG) (r : VarL) (v : Val) :
    (Act.rd x r v).isRd := by simp [isRd]

@[simp] theorem not_isRd_wr (x : VarG) (v : Val) :
    ¬ (Act.wr x v : Act VarG VarL Val).isRd := by simp [isRd]

@[simp] theorem not_isRd_fence :
    ¬ (Act.fence : Act VarG VarL Val).isRd := by simp [isRd]

/-- Predicate characterizing write actions `Wr` (`main.tex:159`). -/
def isWr (a : Act VarG VarL Val) : Prop :=
  a.rdval = none ∧ a.wrval ≠ none

theorem isWr_iff (a : Act VarG VarL Val) :
    a.isWr ↔ ∃ x v, a = .wr x v := by
  cases a <;> simp [isWr]

@[simp] theorem isWr_wr (x : VarG) (v : Val) :
    (Act.wr x v : Act VarG VarL Val).isWr := by simp [isWr]

@[simp] theorem not_isWr_rd (x : VarG) (r : VarL) (v : Val) :
    ¬ (Act.rd x r v).isWr := by simp [isWr]

@[simp] theorem not_isWr_fence :
    ¬ (Act.fence : Act VarG VarL Val).isWr := by simp [isWr]

/-- Two actions access disjoint global variables (`var(a) ≠ var(b)` with `fence` accessing no
global variable, `main.tex:477,479,523`). -/
def disjointVar (a b : Act VarG VarL Val) : Prop :=
  ∀ x, a.var = some x → b.var ≠ some x

theorem disjointVar_iff (a b : Act VarG VarL Val) :
    a.disjointVar b ↔ ∀ x, a.var = some x → b.var ≠ some x := Iff.rfl

@[simp] theorem disjointVar_fence_left (b : Act VarG VarL Val) :
    (Act.fence : Act VarG VarL Val).disjointVar b := by
  intro x hx; cases hx

@[simp] theorem disjointVar_fence_right (a : Act VarG VarL Val) :
    a.disjointVar .fence := by
  intro x _ hx; cases hx

theorem disjointVar_symm {a b : Act VarG VarL Val} (h : a.disjointVar b) :
    b.disjointVar a := by
  intro x hbx hax
  exact h x hax hbx

/-- Set `Act_{|x}` of all actions operating on global variable `x` (`main.tex:159`). -/
def actOn (x : VarG) : Set (Act VarG VarL Val) :=
  {a | a.var = some x}

/-- Set `Rd_{|x}` of all read actions operating on global variable `x` (`main.tex:159`). -/
def rdOn (x : VarG) : Set (Act VarG VarL Val) :=
  {a | a.isRd ∧ a.var = some x}

/-- Set `Wr_{|x}` of all write actions operating on global variable `x` (`main.tex:159`). -/
def wrOn (x : VarG) : Set (Act VarG VarL Val) :=
  {a | a.isWr ∧ a.var = some x}

/-- Set `Rd_{|x}[v]` of all read actions on `x` reading value `v` (`main.tex:159`). -/
def rdOnVal (x : VarG) (v : Val) : Set (Act VarG VarL Val) :=
  {a | a.isRd ∧ a.var = some x ∧ a.rdval = some v}

/-- Set `Wr_{|x}[v]` of all write actions on `x` writing value `v` (`main.tex:159`). -/
def wrOnVal (x : VarG) (v : Val) : Set (Act VarG VarL Val) :=
  {a | a.isWr ∧ a.var = some x ∧ a.wrval = some v}

theorem mem_actOn_iff {x : VarG} {a : Act VarG VarL Val} :
    a ∈ actOn x ↔ a.var = some x := Iff.rfl

theorem mem_rdOn_iff {x : VarG} {a : Act VarG VarL Val} :
    a ∈ rdOn x ↔ ∃ r v, a = .rd x r v := by
  cases a with
  | rd y r v =>
    simp only [rdOn, Set.mem_ofPred_eq, isRd_rd, var_rd, Option.some.injEq, true_and,
      Act.rd.injEq]
    constructor
    · rintro rfl; exact ⟨r, v, rfl, rfl, rfl⟩
    · rintro ⟨_, _, h, _, _⟩; exact h
  | wr y v => simp [rdOn]
  | fence => simp [rdOn]

theorem mem_rdOnVal_iff {x : VarG} {v : Val} {a : Act VarG VarL Val} :
    a ∈ rdOnVal x v ↔ ∃ r, a = .rd x r v := by
  cases a with
  | rd y r u =>
    simp only [rdOnVal, Set.mem_ofPred_eq, isRd_rd, var_rd, rdval_rd, Option.some.injEq,
      true_and, Act.rd.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨r, rfl, rfl, rfl⟩
    · rintro ⟨_, h1, _, h2⟩; exact ⟨h1, h2⟩
  | wr y u => simp [rdOnVal]
  | fence => simp [rdOnVal]

theorem mem_wrOn_iff {x : VarG} {a : Act VarG VarL Val} :
    a ∈ wrOn x ↔ ∃ v, a = .wr x v := by
  cases a with
  | rd y r v => simp [wrOn]
  | wr y v =>
    simp only [wrOn, Set.mem_ofPred_eq, isWr_wr, var_wr, Option.some.injEq, true_and,
      Act.wr.injEq]
    constructor
    · rintro rfl; exact ⟨v, rfl, rfl⟩
    · rintro ⟨_, h, _⟩; exact h
  | fence => simp [wrOn]

theorem mem_wrOnVal_iff {x : VarG} {v : Val} {a : Act VarG VarL Val} :
    a ∈ wrOnVal x v ↔ a = .wr x v := by
  cases a with
  | rd y r u => simp [wrOnVal]
  | wr y u =>
    simp only [wrOnVal, Set.mem_ofPred_eq, isWr_wr, var_wr, wrval_wr, Option.some.injEq,
      true_and, Act.wr.injEq]
  | fence => simp [wrOnVal]

theorem rd_mem_rdOn (x : VarG) (r : VarL) (v : Val) :
    Act.rd x r v ∈ rdOn x :=
  ⟨isRd_rd x r v, var_rd x r v⟩

theorem rd_mem_rdOnVal (x : VarG) (r : VarL) (v : Val) :
    Act.rd x r v ∈ rdOnVal x v :=
  ⟨isRd_rd x r v, var_rd x r v, rdval_rd x r v⟩

theorem wr_mem_wrOn (x : VarG) (v : Val) :
    (Act.wr x v : Act VarG VarL Val) ∈ wrOn x :=
  ⟨isWr_wr x v, var_wr x v⟩

theorem wr_mem_wrOnVal (x : VarG) (v : Val) :
    (Act.wr x v : Act VarG VarL Val) ∈ wrOnVal x v :=
  ⟨isWr_wr x v, var_wr x v, wrval_wr x v⟩

end Act

/-- Right-hand side expression `E ::= v | e` (Section 2.1, `main.tex:146`). -/
inductive Rhs (VarL : Type v) (Val : Type w) : Type (max v w) where
  /-- Constant value `v ∈ Val`. -/
  | val (v : Val)
  /-- Arithmetic expression `e ∈ Exp` evaluated in the local register state. -/
  | expr (e : (VarL → Val) → Val)

/-- Evaluation `⟦E⟧_{ls}` of an RHS expression in local state `ls` (`main.tex:162`). -/
def Rhs.eval {VarL : Type v} {Val : Type w} (ls : VarL → Val) : Rhs VarL Val → Val
  | .val v => v
  | .expr e => e ls

@[simp] theorem Rhs.eval_val {VarL : Type v} {Val : Type w} (ls : VarL → Val) (v : Val) :
    (Rhs.val v).eval ls = v := by rfl

@[simp] theorem Rhs.eval_expr {VarL : Type v} {Val : Type w} (ls : VarL → Val)
    (e : (VarL → Val) → Val) :
    (Rhs.expr e).eval ls = e ls := by rfl

/-- Atomic commands `com` (Section 2.1, `main.tex:147`). -/
inductive BasicCom (VarG : Type u) (VarL : Type v) (Val : Type w) : Type (max u v w) where
  /-- No-op `skip`. -/
  | skip
  /-- Memory fence `fnc`. -/
  | fnc
  /-- Local register assignment `r := E`. -/
  | assignReg (r : VarL) (e : Rhs VarL Val)
  /-- Load global variable into register `r := x`. -/
  | load (r : VarL) (x : VarG)
  /-- Store expression into global variable `x := E`. -/
  | store (x : VarG) (e : Rhs VarL Val)

/-- Sequential commands `Com` (Section 2.1, `main.tex:148`). -/
inductive Com (VarG : Type u) (VarL : Type v) (Val : Type w) : Type (max u v w) where
  /-- Atomic command `com`. -/
  | basic (c : BasicCom VarG VarL Val)
  /-- Sequential composition `C₁; C₂`. -/
  | seq (c₁ c₂ : Com VarG VarL Val)
  /-- Conditional `if b then C₁ else C₂`. -/
  | ite (b : (VarL → Val) → Prop) (c₁ c₂ : Com VarG VarL Val)
  /-- Loop `while b do C`. -/
  | while (b : (VarL → Val) → Prop) (body : Com VarG VarL Val)

/-- Local sequential operational semantics `(C, ls) →^a (C', ls')`
(Figure 1, `fig:locprosem`, `main.tex:114-135`, plus local constant rule `main.tex:159,322`). -/
inductive LocalStep {VarG : Type u} {VarL : Type v} {Val : Type w} [DecidableEq VarL] :
    Com VarG VarL Val → (VarL → Val) → ActExt VarG VarL Val →
    Com VarG VarL Val → (VarL → Val) → Prop where
  /-- Rule `Exp`: `(r := e, ls) →^τ (skip, ls[r := ⟦e⟧_{ls}])`. -/
  | exp (r : VarL) (e : (VarL → Val) → Val) (ls : VarL → Val) :
      LocalStep (.basic (.assignReg r (.expr e))) ls .tau
        (.basic .skip) (Function.update ls r (e ls))
  /-- Local constant assignment `(r := v, ls) →^{r:=v} (skip, ls[r := v])`. -/
  | locVal (r : VarL) (v : Val) (ls : VarL → Val) :
      LocalStep (.basic (.assignReg r (.val v))) ls (.loc r v)
        (.basic .skip) (Function.update ls r v)
  /-- Rule `Write`: `(x := E, ls) →^{wr(x, ⟦E⟧_{ls})} (skip, ls)`. -/
  | write (x : VarG) (e : Rhs VarL Val) (ls : VarL → Val) :
      LocalStep (.basic (.store x e)) ls (.mem (.wr x (e.eval ls)))
        (.basic .skip) ls
  /-- Rule `Read`: `(r := x, ls) →^{rd(x, r, v)} (skip, ls[r := v])` for arbitrary `v`. -/
  | read (r : VarL) (x : VarG) (v : Val) (ls : VarL → Val) :
      LocalStep (.basic (.load r x)) ls (.mem (.rd x r v))
        (.basic .skip) (Function.update ls r v)
  /-- Rule `Fence`: `(fnc, ls) →^{fence} (skip, ls)`. -/
  | fence (ls : VarL → Val) :
      LocalStep (.basic .fnc) ls (.mem .fence) (.basic .skip) ls
  /-- Rule `ParCom`: step the left component of a sequential composition. -/
  | seqLeft {c₁ c₁' c₂ : Com VarG VarL Val} {ls ls' : VarL → Val} {a : ActExt VarG VarL Val} :
      LocalStep c₁ ls a c₁' ls' →
      LocalStep (.seq c₁ c₂) ls a (.seq c₁' c₂) ls'
  /-- Rule `Skip`: `(skip; C₂, ls) →^τ (C₂, ls)`. -/
  | skipSeq (c₂ : Com VarG VarL Val) (ls : VarL → Val) :
      LocalStep (.seq (.basic .skip) c₂) ls .tau c₂ ls
  /-- Rule `If1`: true branch of conditional. -/
  | ifTrue {b : (VarL → Val) → Prop} (c₁ c₂ : Com VarG VarL Val) {ls : VarL → Val} :
      b ls → LocalStep (.ite b c₁ c₂) ls .tau c₁ ls
  /-- Rule `If2`: false branch of conditional. -/
  | ifFalse {b : (VarL → Val) → Prop} (c₁ c₂ : Com VarG VarL Val) {ls : VarL → Val} :
      ¬ b ls → LocalStep (.ite b c₁ c₂) ls .tau c₂ ls
  /-- Rule `While1`: unfold loop when guard holds. -/
  | whileTrue {b : (VarL → Val) → Prop} (body : Com VarG VarL Val) {ls : VarL → Val} :
      b ls → LocalStep (.while b body) ls .tau (.seq body (.while b body)) ls
  /-- Rule `While2`: exit loop when guard fails. -/
  | whileFalse {b : (VarL → Val) → Prop} (body : Com VarG VarL Val) {ls : VarL → Val} :
      ¬ b ls → LocalStep (.while b body) ls .tau (.basic .skip) ls

/-- Concurrent program step `Par` (`(Π, lst) →^a_t (Π[t := C], lst[t := ls])`, `main.tex:164`). -/
inductive ParStep {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z}
    [DecidableEq Tid] [DecidableEq VarL] :
    (Tid → Com VarG VarL Val) → (Tid → VarL → Val) → Tid → ActExt VarG VarL Val →
    (Tid → Com VarG VarL Val) → (Tid → VarL → Val) → Prop where
  /-- Rule `Par`: thread `t` executes a local step updating `prog(t)` and `lst(t)`. -/
  | par {prog : Tid → Com VarG VarL Val} {lst : Tid → VarL → Val}
      {t : Tid} {a : ActExt VarG VarL Val} {c' : Com VarG VarL Val} {ls' : VarL → Val} :
      LocalStep (prog t) (lst t) a c' ls' →
      ParStep prog lst t a (Function.update prog t c') (Function.update lst t ls')

/-! ### Transition Systems, Traces, and Combined Semantics (Sections 2.3, 3, 4) -/

/-- A thread-indexed transition system `TS = (Act, Σ, I, T)` (Section 3, `main.tex:358`),
extending `Cslib.LTS State (Tid × Act)` with a set of initial states `init`. -/
@[ext]
structure TransitionSystem (Tid : Type u) (Act : Type v) (State : Type w) extends
    Cslib.LTS State (Tid × Act) where
  /-- Set of initial states `I ⊆ Σ`. -/
  init : Set State

namespace TransitionSystem

variable {Tid : Type u} {Act : Type v} {State : Type w}

/-- Thread-and-action transition relation `T(t, a) ⊆ Σ × Σ`. -/
def T (ts : TransitionSystem Tid Act State) (t : Tid) (a : Act) : State → State → Prop :=
  fun σ σ' ↦ ts.Tr σ (t, a) σ'

theorem T_iff (ts : TransitionSystem Tid Act State) (t : Tid) (a : Act) (σ σ' : State) :
    ts.T t a σ σ' ↔ ts.Tr σ (t, a) σ' := Iff.rfl

/-- Transition relation `T(t, A) = ⋃_{a ∈ A} T(t, a)` for an action set `A ⊆ Act`. -/
def TSet (ts : TransitionSystem Tid Act State) (t : Tid) (A : Set Act) : State → State → Prop :=
  fun σ σ' ↦ ∃ a ∈ A, ts.T t a σ σ'

theorem TSet_iff (ts : TransitionSystem Tid Act State) (t : Tid) (A : Set Act) (σ σ' : State) :
    ts.TSet t A σ σ' ↔ ∃ a ∈ A, ts.T t a σ σ' := Iff.rfl

/-- Multi-step execution `σ₀ ⇒^α σ` along an action sequence `α : List Act`
(Section 4, `main.tex:591-592`), built over `Cslib.LTS.MTr`. -/
def Exec (ts : TransitionSystem Tid Act State) (σ₀ : State) (α : List Act) (σ : State) : Prop :=
  ∃ μs : List (Tid × Act), μs.map Prod.snd = α ∧ ts.toLTS.MTr σ₀ μs σ

theorem exec_iff (ts : TransitionSystem Tid Act State) (σ₀ : State) (α : List Act) (σ : State) :
    ts.Exec σ₀ α σ ↔ ∃ μs : List (Tid × Act), μs.map Prod.snd = α ∧ ts.toLTS.MTr σ₀ μs σ :=
  Iff.rfl

theorem exec_nil (ts : TransitionSystem Tid Act State) (σ : State) : ts.Exec σ [] σ :=
  ⟨[], rfl, .refl⟩

theorem exec_nil_iff (ts : TransitionSystem Tid Act State) (σ₀ σ : State) :
    ts.Exec σ₀ [] σ ↔ σ₀ = σ := by
  constructor
  · rintro ⟨μs, hmap, hmtr⟩
    cases μs with
    | nil => exact hmtr.nil_eq
    | cons _ _ => simp at hmap
  · rintro rfl; exact ts.exec_nil σ₀

theorem exec_cons_iff (ts : TransitionSystem Tid Act State) (σ₀ σ : State) (a : Act)
    (α : List Act) :
    ts.Exec σ₀ (a :: α) σ ↔ ∃ t σ₁, ts.T t a σ₀ σ₁ ∧ ts.Exec σ₁ α σ := by
  constructor
  · rintro ⟨μs, hmap, hmtr⟩
    cases μs with
    | nil => simp at hmap
    | cons μ μs' =>
      rcases μ with ⟨t, a'⟩
      simp only [List.map_cons, List.cons.injEq] at hmap
      rcases hmap with ⟨rfl, rfl⟩
      rw [Cslib.LTS.MTr.cons_iff] at hmtr
      rcases hmtr with ⟨σ₁, htr, hmtr'⟩
      exact ⟨t, σ₁, htr, μs', rfl, hmtr'⟩
  · rintro ⟨t, σ₁, htr, μs', rfl, hmtr'⟩
    exact ⟨(t, a) :: μs', rfl, .stepL htr hmtr'⟩

theorem exec_stepR {ts : TransitionSystem Tid Act State} {σ₀ σ₁ σ₂ : State} {α : List Act}
    {t : Tid} {a : Act} (h₁ : ts.Exec σ₀ α σ₁) (h₂ : ts.T t a σ₁ σ₂) :
    ts.Exec σ₀ (α ++ [a]) σ₂ := by
  rcases h₁ with ⟨μs, rfl, hmtr⟩
  exact ⟨μs ++ [(t, a)], by simp, hmtr.stepR ts.toLTS h₂⟩

/-- Set of finite traces `traces(TS) ⊆ Act*` (Section 4, `main.tex:591-592`). -/
def traces (ts : TransitionSystem Tid Act State) : Set (List Act) :=
  {α | ∃ σ₀ ∈ ts.init, ∃ σ, ts.Exec σ₀ α σ}

theorem mem_traces_iff (ts : TransitionSystem Tid Act State) (α : List Act) :
    α ∈ ts.traces ↔ ∃ σ₀ ∈ ts.init, ∃ σ, ts.Exec σ₀ α σ := Iff.rfl

/-- Reachability of state `σ` from an initial state of `ts`. -/
def Reachable (ts : TransitionSystem Tid Act State) (σ : State) : Prop :=
  ∃ σ₀ ∈ ts.init, ∃ α, ts.Exec σ₀ α σ

theorem reachable_iff (ts : TransitionSystem Tid Act State) (σ : State) :
    ts.Reachable σ ↔ ∃ σ₀ ∈ ts.init, ∃ α, ts.Exec σ₀ α σ := Iff.rfl

end TransitionSystem

/-- Trace equivalence `traces(TS_A) = traces(TS_C)` (Section 4, `main.tex:592`). -/
def TraceEquiv {Tid : Type u} {Act : Type v} {StateA : Type w} {StateC : Type z}
    (tsA : TransitionSystem Tid Act StateA) (tsC : TransitionSystem Tid Act StateC) : Prop :=
  tsA.traces = tsC.traces

theorem traceEquiv_iff {Tid : Type u} {Act : Type v} {StateA : Type w} {StateC : Type z}
    (tsA : TransitionSystem Tid Act StateA) (tsC : TransitionSystem Tid Act StateC) :
    TraceEquiv tsA tsC ↔ tsA.traces = tsC.traces := Iff.rfl

/-- Combined program-and-memory operational semantics (`Silent`, `Local`, `Memory` rules,
Section 2.3, `main.tex:319-325`). -/
inductive CombinedStep {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z}
    {State : Type*} [DecidableEq Tid] [DecidableEq VarL]
    (ts : TransitionSystem Tid (Act VarG VarL Val) State) :
    (Tid → Com VarG VarL Val) → (Tid → VarL → Val) → State →
    Tid → ActExt VarG VarL Val →
    (Tid → Com VarG VarL Val) → (Tid → VarL → Val) → State → Prop where
  /-- Rule `Silent`: silent program step leaves memory state unchanged. -/
  | silent {prog prog' : Tid → Com VarG VarL Val} {lst lst' : Tid → VarL → Val}
      {σ : State} {t : Tid} :
      ParStep prog lst t .tau prog' lst' →
      CombinedStep ts prog lst σ t .tau prog' lst' σ
  /-- Rule `Local`: direct register assignment leaves memory state unchanged. -/
  | localAssign {prog prog' : Tid → Com VarG VarL Val} {lst lst' : Tid → VarL → Val}
      {σ : State} {t : Tid} {r : VarL} {v : Val} :
      ParStep prog lst t (.loc r v) prog' lst' →
      CombinedStep ts prog lst σ t (.loc r v) prog' lst' σ
  /-- Rule `Memory`: memory-visible program action synchronized with `ts.T t a`. -/
  | memory {prog prog' : Tid → Com VarG VarL Val} {lst lst' : Tid → VarL → Val}
      {σ σ' : State} {t : Tid} {a : Act VarG VarL Val} :
      ParStep prog lst t (.mem a) prog' lst' →
      ts.T t a σ σ' →
      CombinedStep ts prog lst σ t (.mem a) prog' lst' σ'

/-- Lifted state-level transition relation on combined `(lst, σ)` states induced by
thread `t` performing memory action `a ∈ Act` (matching `Memory` + `Read`/`Write`/`Fence`). -/
def LiftedMemStep {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z} {State : Type*}
    [DecidableEq Tid] [DecidableEq VarL]
    (ts : TransitionSystem Tid (Act VarG VarL Val) State)
    (t : Tid) (a : Act VarG VarL Val) :
    ((Tid → VarL → Val) × State) → ((Tid → VarL → Val) × State) → Prop :=
  fun st st' ↦
    ts.T t a st.2 st'.2 ∧
    match a with
    | .rd _ r v => st'.1 = Function.update st.1 t (Function.update (st.1 t) r v)
    | .wr _ _ => st'.1 = st.1
    | .fence => st'.1 = st.1

theorem liftedMemStep_iff {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z}
    {State : Type*} [DecidableEq Tid] [DecidableEq VarL]
    (ts : TransitionSystem Tid (Act VarG VarL Val) State)
    (t : Tid) (a : Act VarG VarL Val) (st st' : (Tid → VarL → Val) × State) :
    LiftedMemStep ts t a st st' ↔
      ts.T t a st.2 st'.2 ∧
      match a with
      | .rd _ r v => st'.1 = Function.update st.1 t (Function.update (st.1 t) r v)
      | .wr _ _ => st'.1 = st.1
      | .fence => st'.1 = st.1 := Iff.rfl

theorem liftedMemStep_rd_iff {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z}
    {State : Type*} [DecidableEq Tid] [DecidableEq VarL]
    (ts : TransitionSystem Tid (Act VarG VarL Val) State)
    (t : Tid) (x : VarG) (r : VarL) (v : Val) (lst lst' : Tid → VarL → Val) (σ σ' : State) :
    LiftedMemStep ts t (.rd x r v) (lst, σ) (lst', σ') ↔
      ts.T t (.rd x r v) σ σ' ∧
        lst' = Function.update lst t (Function.update (lst t) r v) := Iff.rfl

theorem liftedMemStep_wr_iff {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z}
    {State : Type*} [DecidableEq Tid] [DecidableEq VarL]
    (ts : TransitionSystem Tid (Act VarG VarL Val) State)
    (t : Tid) (x : VarG) (v : Val) (lst lst' : Tid → VarL → Val) (σ σ' : State) :
    LiftedMemStep ts t (.wr x v) (lst, σ) (lst', σ') ↔
      ts.T t (.wr x v) σ σ' ∧ lst' = lst := Iff.rfl

theorem liftedMemStep_fence_iff {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z}
    {State : Type*} [DecidableEq Tid] [DecidableEq VarL]
    (ts : TransitionSystem Tid (Act VarG VarL Val) State)
    (t : Tid) (lst lst' : Tid → VarL → Val) (σ σ' : State) :
    LiftedMemStep ts t .fence (lst, σ) (lst', σ') ↔
      ts.T t .fence σ σ' ∧ lst' = lst := Iff.rfl

/-! ### Weakest Liberal Precondition Transformer (Section 3, Figure 5) -/

/-- Weakest liberal precondition `wlp(R, P) = {σ | ∀ σ', R σ σ' → σ' ∈ P}`
(Section 3, `main.tex:362`). -/
def wlp {State : Type u} (R : State → State → Prop) (P : Set State) : Set State :=
  {σ | ∀ σ', R σ σ' → σ' ∈ P}

theorem mem_wlp_iff {State : Type u} {R : State → State → Prop} {P : Set State} {σ : State} :
    σ ∈ wlp R P ↔ ∀ σ', R σ σ' → σ' ∈ P := Iff.rfl

/-- Disabled states `dis(R) = wlp(R, ∅)` (Section 3, `main.tex:368`). -/
def dis {State : Type u} (R : State → State → Prop) : Set State :=
  wlp R ∅

theorem mem_dis_iff {State : Type u} {R : State → State → Prop} {σ : State} :
    σ ∈ dis R ↔ ∀ σ', ¬ R σ σ' := by
  simp only [dis, mem_wlp_iff, Set.mem_empty_iff_false, imp_false]

/-- Relational image `R[S] = {σ' | ∃ σ ∈ S, R σ σ'}` (Section 3, Figure 5, `main.tex:345`). -/
def relImage {State : Type u} (R : State → State → Prop) (S : Set State) : Set State :=
  {σ' | ∃ σ ∈ S, R σ σ'}

theorem mem_relImage_iff {State : Type u} {R : State → State → Prop} {S : Set State}
    {σ' : State} :
    σ' ∈ relImage R S ↔ ∃ σ ∈ S, R σ σ' := Iff.rfl

/-- Non-aborting property of `wlp` (Figure 5, `main.tex:338`). -/
@[simp] theorem wlp_univ {State : Type u} (R : State → State → Prop) :
    wlp R Set.univ = Set.univ := by
  ext σ; simp [mem_wlp_iff]

/-- (Anti)-monotonicity of `wlp` (Figure 5, `main.tex:340`). -/
@[gcongr] theorem wlp_anti_mono {State : Type u} {R R' : State → State → Prop} {P P' : Set State}
    (hR : R' ≤ R) (hP : P ⊆ P') :
    wlp R P ⊆ wlp R' P' := by
  intro σ hσ σ' hR'
  exact hP (hσ σ' (hR σ σ' hR'))

/-- Composition property of `wlp` (Figure 5, `main.tex:343`). -/
theorem wlp_comp {State : Type u} (R R' : State → State → Prop) (P : Set State) :
    wlp R (wlp R' P) = wlp (Relation.Comp R R') P := by
  ext σ
  simp only [mem_wlp_iff, Relation.Comp]
  constructor
  · rintro h σ'' ⟨σ', h1, h2⟩
    exact h σ' h1 σ'' h2
  · intro h σ' h1 σ'' h2
    exact h σ'' ⟨σ', h1, h2⟩

/-- Relation application property of `wlp` (Figure 5, `main.tex:345`). -/
theorem relImage_wlp_subset {State : Type u} (R : State → State → Prop) (P : Set State) :
    relImage R (wlp R P) ⊆ P := by
  rintro σ' ⟨σ, hσ, hR⟩
  exact hσ σ' hR

/-- Conjunctivity of `wlp` (Figure 5, `main.tex:347-348`). -/
theorem wlp_inter {State : Type u} (R : State → State → Prop) (P Q : Set State) :
    wlp R P ∩ wlp R Q = wlp R (P ∩ Q) := by
  ext σ
  simp only [Set.mem_inter_iff, mem_wlp_iff]
  exact ⟨fun ⟨hP, hQ⟩ σ' hR ↦ ⟨hP σ' hR, hQ σ' hR⟩,
    fun h ↦ ⟨fun σ' hR ↦ (h σ' hR).1, fun σ' hR ↦ (h σ' hR).2⟩⟩

/-- Indexed conjunctivity of `wlp`. -/
theorem wlp_iInter {State : Type u} {ι : Sort*} (R : State → State → Prop) (P : ι → Set State) :
    wlp R (⋂ i, P i) = ⋂ i, wlp R (P i) := by
  ext σ
  simp only [mem_wlp_iff, Set.mem_iInter]
  exact ⟨fun h i σ' hR ↦ h σ' hR i, fun h σ' hR i ↦ h i σ' hR⟩

/-- Disjunctivity of `wlp` (Figure 5, `main.tex:350-351`). -/
theorem wlp_union_subset {State : Type u} (R : State → State → Prop) (P Q : Set State) :
    wlp R P ∪ wlp R Q ⊆ wlp R (P ∪ Q) := by
  rintro σ (hP | hQ) σ' hR
  · exact Or.inl (hP σ' hR)
  · exact Or.inr (hQ σ' hR)

/-- `wlp` under the identity relation is the identity. -/
@[simp] theorem wlp_eq {State : Type u} (P : Set State) :
    wlp Eq P = P := by
  ext σ
  simp only [mem_wlp_iff]
  exact ⟨fun h ↦ h σ rfl, fun h _ hEq ↦ hEq ▸ h⟩

/-- Disjointness of `dis R` and `Relation.dom R`. -/
theorem mem_dis_iff_not_mem_dom {State : Type u} {R : State → State → Prop} {σ : State} :
    σ ∈ dis R ↔ σ ∉ Relation.dom R := by
  simp only [mem_dis_iff, Relation.mem_dom, not_exists]

/-! ### View-Preserving Simulation and View-Based Assertions (Section 3) -/

/-- A candidate relation `R` for a view-preserving simulation satisfies semi-commutation
(`eqn:vps1`) and view maximality preservation (`eqn:vps2`) (Definition `def:beta`,
`main.tex:405-417`). -/
structure IsVpsCandidate {Tid : Type u} {Act : Type v} {State : Type w}
    (ts : TransitionSystem Tid Act State) (vmax : Tid → Act → Set State)
    (R : State → State → Prop) : Prop where
  /-- Semi-commutation (`eqn:vps1`): `R ⨾ T(t, a) ⊆ T(t, a) ⨾ R`. -/
  semiComm : ∀ t a, Relation.Comp R (ts.T t a) ≤ Relation.Comp (ts.T t a) R
  /-- View maximality (`eqn:vps2`): `vmax(t, a) ⊆ wlp(R, vmax(t, a))`. -/
  preservesVmax : ∀ t a, vmax t a ⊆ wlp R (vmax t a)

/-- The view-preserving simulation `β` (Definition `def:beta`, `main.tex:405-417`):
the weakest (largest) relation satisfying `eqn:vps1` and `eqn:vps2`. -/
def vps {Tid : Type u} {Act : Type v} {State : Type w}
    (ts : TransitionSystem Tid Act State) (vmax : Tid → Act → Set State) :
    State → State → Prop :=
  fun σ σ' ↦ ∃ R, IsVpsCandidate ts vmax R ∧ R σ σ'

theorem vps_iff {Tid : Type u} {Act : Type v} {State : Type w}
    (ts : TransitionSystem Tid Act State) (vmax : Tid → Act → Set State) (σ σ' : State) :
    vps ts vmax σ σ' ↔ ∃ R, IsVpsCandidate ts vmax R ∧ R σ σ' := Iff.rfl

/-- `β`-stability of a predicate `P ⊆ Σ` (Definition, `main.tex:446-449`):
`P ⊆ wlp(β, P)`. -/
def BetaStable {Tid : Type u} {Act : Type v} {State : Type w}
    (ts : TransitionSystem Tid Act State) (vmax : Tid → Act → Set State) (P : Set State) : Prop :=
  P ⊆ wlp (vps ts vmax) P

theorem betaStable_iff {Tid : Type u} {Act : Type v} {State : Type w}
    (ts : TransitionSystem Tid Act State) (vmax : Tid → Act → Set State) (P : Set State) :
    BetaStable ts vmax P ↔ P ⊆ wlp (vps ts vmax) P := Iff.rfl

/-- Impossible value assertion `[x ≉ v]_t := dis(T(t, Rd_{|x}[v]))`
(Definition `def:assertions`, `main.tex:433`). -/
def impossibleVal {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z} {State : Type*}
    (ts : TransitionSystem Tid (Act VarG VarL Val) State) (t : Tid) (x : VarG) (v : Val) :
    Set State :=
  dis (ts.TSet t (Act.rdOnVal x v))

theorem mem_impossibleVal_iff {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z}
    {State : Type*} (ts : TransitionSystem Tid (Act VarG VarL Val) State)
    (t : Tid) (x : VarG) (v : Val) (σ : State) :
    σ ∈ impossibleVal ts t x v ↔ ∀ r σ', ¬ ts.T t (.rd x r v) σ σ' := by
  simp only [impossibleVal, mem_dis_iff, TransitionSystem.TSet_iff, Act.mem_rdOnVal_iff]
  constructor
  · intro h r σ' hT
    exact h σ' ⟨.rd x r v, ⟨r, rfl⟩, hT⟩
  · rintro h σ' ⟨_, ⟨r, rfl⟩, hT⟩
    exact h r σ' hT

/-- Definite value assertion `[x ≡ v]_t := ⋂_{u ≠ v} [x ≉ u]_t`
(Definition `def:assertions`, `main.tex:434-435`). -/
def definiteVal {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z} {State : Type*}
    (ts : TransitionSystem Tid (Act VarG VarL Val) State) (t : Tid) (x : VarG) (v : Val) :
    Set State :=
  ⋂ (u : Val) (_ : u ≠ v), impossibleVal ts t x u

theorem mem_definiteVal_iff {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z}
    {State : Type*} (ts : TransitionSystem Tid (Act VarG VarL Val) State)
    (t : Tid) (x : VarG) (v : Val) (σ : State) :
    σ ∈ definiteVal ts t x v ↔ ∀ u, u ≠ v → σ ∈ impossibleVal ts t x u := by
  simp only [definiteVal, Set.mem_iInter]

/-- Maximal view assertion `x_{↑ t} := ⋂_{a ∈ Act_{|x}} vmax(t, a)`
(Definition `def:assertions`, `main.tex:436-437`). -/
def maxView {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z} {State : Type*}
    (vmax : Tid → Act VarG VarL Val → Set State) (t : Tid) (x : VarG) : Set State :=
  ⋂ (a : Act VarG VarL Val) (_ : a ∈ Act.actOn x), vmax t a

theorem mem_maxView_iff {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z}
    {State : Type*} (vmax : Tid → Act VarG VarL Val → Set State) (t : Tid) (x : VarG)
    (σ : State) :
    σ ∈ maxView vmax t x ↔ ∀ a : Act VarG VarL Val, a.var = some x → σ ∈ vmax t a := by
  simp only [maxView, Set.mem_iInter, Act.mem_actOn_iff]

/-- Synced value assertion `[x = v]_t := [x ≡ v]_t ∩ x_{↑ t}`
(Definition `def:assertions`, `main.tex:438-439`). -/
def syncedVal {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z} {State : Type*}
    (ts : TransitionSystem Tid (Act VarG VarL Val) State)
    (vmax : Tid → Act VarG VarL Val → Set State) (t : Tid) (x : VarG) (v : Val) : Set State :=
  definiteVal ts t x v ∩ maxView vmax t x

theorem mem_syncedVal_iff {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z}
    {State : Type*} (ts : TransitionSystem Tid (Act VarG VarL Val) State)
    (vmax : Tid → Act VarG VarL Val → Set State) (t : Tid) (x : VarG) (v : Val) (σ : State) :
    σ ∈ syncedVal ts vmax t x v ↔ σ ∈ definiteVal ts t x v ∧ σ ∈ maxView vmax t x := Iff.rfl

/-- Conditional observation assertion `⟨y = u⟩[x = v]_t := wlp(T(t, rd(y, r, u)), [x = v]_t)`
(Section 5, `main.tex:732`). -/
def condObs {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z} {State : Type*}
    (ts : TransitionSystem Tid (Act VarG VarL Val) State)
    (vmax : Tid → Act VarG VarL Val → Set State)
    (t : Tid) (y : VarG) (r : VarL) (u : Val) (x : VarG) (v : Val) : Set State :=
  wlp (ts.T t (.rd y r u)) (syncedVal ts vmax t x v)

theorem mem_condObs_iff {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z}
    {State : Type*} (ts : TransitionSystem Tid (Act VarG VarL Val) State)
    (vmax : Tid → Act VarG VarL Val → Set State)
    (t : Tid) (y : VarG) (r : VarL) (u : Val) (x : VarG) (v : Val) (σ : State) :
    σ ∈ condObs ts vmax t y r u x v ↔
      ∀ σ', ts.T t (.rd y r u) σ σ' → σ' ∈ syncedVal ts vmax t x v := Iff.rfl

/-! ### The Axiom Hierarchy (Section 3, Figures 6–8) -/

/-- Level `Core` axioms **C1**–**C4** (Figure 6, `fig:core-axioms`, `main.tex:458-473`). -/
structure SatisfiesCore {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z}
    {State : Type*} (ts : TransitionSystem Tid (Act VarG VarL Val) State)
    (vmax : Tid → Act VarG VarL Val → Set State)
    (interf : Tid → Act VarG VarL Val → State → State → Prop) : Prop where
  /-- **C1**: Every initial state is view-maximal for every thread and action. -/
  c1 : ∀ t a, ts.init ⊆ vmax t a
  /-- **C2**: A transition by a view-maximal thread `t` can be mimicked by any thread `t'`
  up to `β`. -/
  c2 : ∀ σ σ' t t' a, σ ∈ vmax t a → ts.T t a σ σ' →
    ∃ τ, vps ts vmax σ' τ ∧ Relation.Comp (ts.T t' a) (vps ts vmax) σ τ
  /-- **C3**: `T(t, a) ⊆ β ⨾ interf(t, a) ⨾ β`. -/
  c3 : ∀ t a, ts.T t a ≤ Relation.Comp (vps ts vmax) (Relation.Comp (interf t a) (vps ts vmax))
  /-- **C4**: Interference of thread `t` preserves `t`'s view maximality. -/
  c4 : ∀ t a b, vmax t a ⊆ wlp (interf t b) (vmax t a)

/-- Level `SharedVars` axioms extending `Core` with **SV1**, **SV2**, **RW1**–**RW7**
(Figure 7, `fig:sv-axioms`, `main.tex:475-496`). -/
structure SatisfiesSharedVars {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z}
    {State : Type*} (ts : TransitionSystem Tid (Act VarG VarL Val) State)
    (vmax : Tid → Act VarG VarL Val → Set State)
    (interf : Tid → Act VarG VarL Val → State → State → Prop) : Prop extends
    SatisfiesCore ts vmax interf where
  /-- **SV1**: Interference on a disjoint variable semi-commutes with transitions. -/
  sv1 : ∀ a b t t', a.disjointVar b →
    Relation.Comp (interf t' b) (ts.T t a) ≤ Relation.Comp (ts.T t a) (interf t' b)
  /-- **SV2**: Interference on a disjoint variable preserves view maximality. -/
  sv2 : ∀ a b t t', a.disjointVar b → vmax t a ⊆ wlp (interf t' b) (vmax t a)
  /-- **RW1**: Write interference on `x` semi-commutes with reads of a different value on `x`. -/
  rw1 : ∀ t t' x a_r a_w, a_r ∈ Act.rdOn x → a_w ∈ Act.wrOn x → a_r.rdval ≠ a_w.wrval →
    Relation.Comp (interf t' a_w) (ts.T t a_r) ≤ Relation.Comp (ts.T t a_r) (interf t' a_w)
  /-- **RW2**: Read interference on the same variable semi-commutes with transitions. -/
  rw2 : ∀ a t t' a_r, a_r.isRd → a_r.var = a.var →
    Relation.Comp (interf t' a_r) (ts.T t a) ≤ Relation.Comp (ts.T t a) (interf t' a_r)
  /-- **RW3**: Read interference on the same variable preserves view maximality. -/
  rw3 : ∀ a t t' a_r, a_r.isRd → a_r.var = a.var →
    vmax t a ⊆ wlp (interf t' a_r) (vmax t a)
  /-- **RW4**: Every state can perform some read on every global variable `x`. -/
  rw4 : ∀ x t, Set.univ ⊆ Relation.dom (ts.TSet t (Act.rdOn x))
  /-- **RW5**: Immediately after writing `v` to `x`, thread `t` can read `v` from `x`. -/
  rw5 : ∀ x t a_w v, a_w ∈ Act.wrOnVal x v →
    Set.univ ⊆ wlp (ts.T t a_w) (Relation.dom (ts.TSet t (Act.rdOnVal x v)))
  /-- **RW6**: A thread with maximal view on `x` has a definite value for `x`. -/
  rw6 : ∀ x t, maxView vmax t x ⊆ ⋃ v : Val, definiteVal ts t x v
  /-- **RW7**: Reading a value `v` just written by a view-maximal thread `t` when `t'` could
  not previously read `v` makes `t'` view-maximal on `x`. -/
  rw7 : ∀ x a_w a_r a t t' v,
    a_w ∈ Act.wrOnVal x v → a_r ∈ Act.rdOnVal x v → a ∈ Act.actOn x → t ≠ t' →
    vmax t a_w ∩ dis (ts.T t' a_r) ⊆
      wlp (ts.T t a_w) (wlp (ts.T t' a_r) (vmax t' a))

/-- Level `MsgPassing` axiom **MP** (Section 3, `main.tex:521-533`). -/
def SatisfiesMP {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z} {State : Type*}
    (ts : TransitionSystem Tid (Act VarG VarL Val) State)
    (vmax : Tid → Act VarG VarL Val → Set State)
    (sync : Act VarG VarL Val → Act VarG VarL Val → Prop) : Prop :=
  ∀ a_w a_r b t t' x v,
    sync a_w a_r → a_w ∈ Act.wrOnVal x v → a_r ∈ Act.rdOnVal x v →
    b.disjointVar a_w → t ≠ t' →
    vmax t b ∩ wlp (ts.T t' a_r) (vmax t' b) ⊆
      wlp (ts.T t a_w) (wlp (ts.T t' a_r) (vmax t' b))

theorem satisfiesMP_iff {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z}
    {State : Type*} (ts : TransitionSystem Tid (Act VarG VarL Val) State)
    (vmax : Tid → Act VarG VarL Val → Set State)
    (sync : Act VarG VarL Val → Act VarG VarL Val → Prop) :
    SatisfiesMP ts vmax sync ↔
      ∀ a_w a_r b t t' x v,
        sync a_w a_r → a_w ∈ Act.wrOnVal x v → a_r ∈ Act.rdOnVal x v →
        b.disjointVar a_w → t ≠ t' →
        vmax t b ∩ wlp (ts.T t' a_r) (vmax t' b) ⊆
          wlp (ts.T t a_w) (wlp (ts.T t' a_r) (vmax t' b)) := Iff.rfl

/-- Level `MsgPassing` extending `SharedVars` with **MP** (`main.tex:519-533`). -/
structure SatisfiesMsgPassing {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z}
    {State : Type*} (ts : TransitionSystem Tid (Act VarG VarL Val) State)
    (vmax : Tid → Act VarG VarL Val → Set State)
    (interf : Tid → Act VarG VarL Val → State → State → Prop)
    (sync : Act VarG VarL Val → Act VarG VarL Val → Prop) : Prop extends
    SatisfiesSharedVars ts vmax interf where
  /-- **MP**: Synchronizing write-read pair transfers view maximality on disjoint variables. -/
  mp : SatisfiesMP ts vmax sync

/-- Level `Fences` axiom **FNC** (Section 3, `main.tex:544-547`). -/
def SatisfiesFNC {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z} {State : Type*}
    (ts : TransitionSystem Tid (Act VarG VarL Val) State)
    (vmax : Tid → Act VarG VarL Val → Set State) : Prop :=
  ∀ a t t', vmax t a ⊆ wlp (ts.T t .fence) (vmax t' a)

theorem satisfiesFNC_iff {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z}
    {State : Type*} (ts : TransitionSystem Tid (Act VarG VarL Val) State)
    (vmax : Tid → Act VarG VarL Val → Set State) :
    SatisfiesFNC ts vmax ↔
      ∀ a t t', vmax t a ⊆ wlp (ts.T t .fence) (vmax t' a) := Iff.rfl

/-- Level `Fences` extending `SharedVars` with **FNC** (`main.tex:542-547`). -/
structure SatisfiesFences {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z}
    {State : Type*} (ts : TransitionSystem Tid (Act VarG VarL Val) State)
    (vmax : Tid → Act VarG VarL Val → Set State)
    (interf : Tid → Act VarG VarL Val → State → State → Prop) : Prop extends
    SatisfiesSharedVars ts vmax interf where
  /-- **FNC**: A fence by a view-maximal thread `t` makes every thread `t'` view-maximal. -/
  fnc : SatisfiesFNC ts vmax

/-! ### Forward and Backward Simulations (Section 4, Definitions `def:fsim` & `def:bsim`) -/

/-- Forward simulation from `tsA` to `tsC` (Definition `def:fsim`, `main.tex:596-604`),
using `Cslib.LTS.IsSimulation` for the step-matching condition. -/
structure IsForwardSimulation {Tid : Type u} {Act : Type v} {StateA : Type w} {StateC : Type z}
    (tsA : TransitionSystem Tid Act StateA) (tsC : TransitionSystem Tid Act StateC)
    (F : StateA → StateC → Prop) : Prop where
  /-- Every initial state of `tsA` is related to some initial state of `tsC`. -/
  init_match : ∀ σ₀ ∈ tsA.init, ∃ σ₀' ∈ tsC.init, F σ₀ σ₀'
  /-- Step simulation via `Cslib.LTS.IsSimulation`. -/
  step_sim : Cslib.LTS.IsSimulation tsA.toLTS tsC.toLTS F

/-- Backward simulation from `tsA` to `tsC` (Definition `def:bsim`, `main.tex:613-620`). -/
structure IsBackwardSimulation {Tid : Type u} {Act : Type v} {StateA : Type w} {StateC : Type z}
    (tsA : TransitionSystem Tid Act StateA) (tsC : TransitionSystem Tid Act StateC)
    (B : StateA → StateC → Prop) : Prop where
  /-- Image of any initial state of `tsA` lies in `tsC.init`. -/
  init_subset : ∀ σ₀ ∈ tsA.init, ∀ σ₀', B σ₀ σ₀' → σ₀' ∈ tsC.init
  /-- Backward step matching for every thread `t` and action `a`. -/
  step_back : ∀ t a σ₁ σ₁' σ₂', B σ₁' σ₂' → tsA.T t a σ₁ σ₁' →
    ∃ σ₂, tsC.T t a σ₂ σ₂' ∧ B σ₁ σ₂
  /-- `B` is total on `StateA`. -/
  total : ∀ σ₁ : StateA, ∃ σ₂ : StateC, B σ₁ σ₂

/-! ### Architectural PSO Semantics (Section 2.2, Figure 3) -/

/-- Update write buffer entry `(t, x)` in a per-thread, per-variable buffer map. -/
def updateBuf {Tid : Type u} {VarG : Type v} {α : Type w} [DecidableEq Tid] [DecidableEq VarG]
    (wb : Tid → VarG → List α) (t : Tid) (x : VarG) (buf : List α) : Tid → VarG → List α :=
  fun t' x' ↦ if t' = t ∧ x' = x then buf else wb t' x'

@[simp] theorem updateBuf_self {Tid : Type u} {VarG : Type v} {α : Type w}
    [DecidableEq Tid] [DecidableEq VarG]
    (wb : Tid → VarG → List α) (t : Tid) (x : VarG) (buf : List α) :
    updateBuf wb t x buf t x = buf := by
  simp [updateBuf]

theorem updateBuf_of_ne {Tid : Type u} {VarG : Type v} {α : Type w}
    [DecidableEq Tid] [DecidableEq VarG]
    (wb : Tid → VarG → List α) {t t' : Tid} {x x' : VarG} (buf : List α)
    (h : t' ≠ t ∨ x' ≠ x) :
    updateBuf wb t x buf t' x' = wb t' x' := by
  simp only [updateBuf, ite_eq_right_iff, and_imp]
  intro ht hx
  rcases h with h | h
  · exact absurd ht h
  · exact absurd hx h

theorem updateBuf_eq_ite {Tid : Type u} {VarG : Type v} {α : Type w}
    [DecidableEq Tid] [DecidableEq VarG]
    (wb : Tid → VarG → List α) (t : Tid) (x : VarG) (buf : List α) (t' : Tid) (x' : VarG) :
    updateBuf wb t x buf t' x' = if t' = t ∧ x' = x then buf else wb t' x' := by rfl

/-- State `σ = (s, wb) ∈ Σ_{PSO}` of the architectural PSO memory model
(Section 2.2, `main.tex:268,271`). -/
@[ext]
structure PSOState (Tid : Type u) (VarG : Type v) (Val : Type w) where
  /-- Shared memory `s : VarG → Val`. -/
  s : VarG → Val
  /-- Per-thread, per-variable FIFO write buffers `wb : Tid → VarG → List Val`. -/
  wb : Tid → VarG → List Val

/-- Initial PSO states `I_{PSO}`: all variables 0 and all write buffers empty
(Section 2.2, `main.tex:271`). -/
def PSOInit {Tid : Type u} {VarG : Type v} {Val : Type w} [Zero Val] :
    Set (PSOState Tid VarG Val) :=
  {σ | (∀ x, σ.s x = 0) ∧ ∀ t x, σ.wb t x = []}

theorem mem_psoInit_iff {Tid : Type u} {VarG : Type v} {Val : Type w} [Zero Val]
    {σ : PSOState Tid VarG Val} :
    σ ∈ PSOInit ↔ (∀ x, σ.s x = 0) ∧ ∀ t x, σ.wb t x = [] := Iff.rfl

/-- Value observable by thread `t` for variable `x` in PSO state `σ` (`val_σ(t, x)`,
`main.tex:268`): last entry of `wb^{t,x}` if nonempty, otherwise `s(x)`. -/
def psoVal {Tid : Type u} {VarG : Type v} {Val : Type w}
    (σ : PSOState Tid VarG Val) (t : Tid) (x : VarG) : Val :=
  (σ.wb t x).getLast?.getD (σ.s x)

theorem psoVal_of_nil {Tid : Type u} {VarG : Type v} {Val : Type w}
    {σ : PSOState Tid VarG Val} {t : Tid} {x : VarG} (h : σ.wb t x = []) :
    psoVal σ t x = σ.s x := by
  simp [psoVal, h]

theorem psoVal_of_append_singleton {Tid : Type u} {VarG : Type v} {Val : Type w}
    {σ : PSOState Tid VarG Val} {t : Tid} {x : VarG} {l : List Val} {v : Val}
    (h : σ.wb t x = l ++ [v]) :
    psoVal σ t x = v := by
  simp [psoVal, h]

/-- Single-step PSO flush transition `σ ⇝^{flush, t}_{PSO} σ'`
(Rule `PSO-Flush`, Figure 3, `main.tex:256-258`). -/
inductive PSOFlushStep {Tid : Type u} {VarG : Type v} {Val : Type w}
    [DecidableEq Tid] [DecidableEq VarG] :
    PSOState Tid VarG Val → Tid → PSOState Tid VarG Val → Prop where
  /-- Flush head value `v` of `σ.wb t x` into shared memory `σ.s[x := v]`. -/
  | flush {σ : PSOState Tid VarG Val} {t : Tid} {x : VarG} {v : Val} {w : List Val} :
      σ.wb t x = v :: w →
      PSOFlushStep σ t ⟨Function.update σ.s x v, updateBuf σ.wb t x w⟩

/-- Reflexive-transitive closure of PSO flushes `FL_{PSO} = (⋃_t ⇝^{flush, t}_{PSO})*`
(Section 2.2, `main.tex:271`). -/
def flPSO {Tid : Type u} {VarG : Type v} {Val : Type w} [DecidableEq Tid] [DecidableEq VarG] :
    PSOState Tid VarG Val → PSOState Tid VarG Val → Prop :=
  Relation.ReflTransGen (fun σ σ' ↦ ∃ t, PSOFlushStep σ t σ')

theorem flPSO_iff {Tid : Type u} {VarG : Type v} {Val : Type w}
    [DecidableEq Tid] [DecidableEq VarG] {σ σ' : PSOState Tid VarG Val} :
    flPSO σ σ' ↔ Relation.ReflTransGen (fun a b ↦ ∃ t, PSOFlushStep a t b) σ σ' := Iff.rfl

theorem flPSO_refl {Tid : Type u} {VarG : Type v} {Val : Type w}
    [DecidableEq Tid] [DecidableEq VarG] (σ : PSOState Tid VarG Val) :
    flPSO σ σ :=
  Relation.ReflTransGen.refl

theorem flPSO_trans {Tid : Type u} {VarG : Type v} {Val : Type w}
    [DecidableEq Tid] [DecidableEq VarG] {σ₁ σ₂ σ₃ : PSOState Tid VarG Val}
    (h₁ : flPSO σ₁ σ₂) (h₂ : flPSO σ₂ σ₃) : flPSO σ₁ σ₃ :=
  Relation.ReflTransGen.trans h₁ h₂

theorem flPSO_single {Tid : Type u} {VarG : Type v} {Val : Type w}
    [DecidableEq Tid] [DecidableEq VarG] {σ σ' : PSOState Tid VarG Val} {t : Tid}
    (h : PSOFlushStep σ t σ') : flPSO σ σ' :=
  Relation.ReflTransGen.single ⟨t, h⟩

/-- Single-step visible PSO transition `σ ⇝^{a, t}_{PSO} σ'`
(Rules `PSO-Read`, `PSO-Write`, `PSO-Fence`, Figure 3, `main.tex:250-255`). -/
inductive PSOActStep {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z}
    [DecidableEq Tid] [DecidableEq VarG] :
    PSOState Tid VarG Val → Tid → Act VarG VarL Val → PSOState Tid VarG Val → Prop where
  /-- Rule `PSO-Read`: read `v = val_σ(t, x)` without changing state. -/
  | read {σ : PSOState Tid VarG Val} {t : Tid} {x : VarG} {r : VarL} {v : Val} :
      v = psoVal σ t x →
      PSOActStep σ t (.rd x r v) σ
  /-- Rule `PSO-Write`: append `v` to `σ.wb t x`. -/
  | write {σ : PSOState Tid VarG Val} {t : Tid} {x : VarG} {v : Val} :
      PSOActStep σ t (.wr x v) ⟨σ.s, updateBuf σ.wb t x (σ.wb t x ++ [v])⟩
  /-- Rule `PSO-Fence`: requires all write buffers of thread `t` to be empty. -/
  | fence {σ : PSOState Tid VarG Val} {t : Tid} :
      (∀ x, σ.wb t x = []) →
      PSOActStep σ t .fence σ

/-- PSO transition system `TS_{PSO} = (Act, Σ_{PSO}, I_{PSO}, T_{PSO})`
with `T_{PSO}(t, a) = FL_{PSO} ⨾ ⇝^{a, t}_{PSO}` (Section 2.2, `main.tex:271`). -/
def tsPSO (Tid : Type u) (VarG : Type v) (VarL : Type w) (Val : Type z)
    [DecidableEq Tid] [DecidableEq VarG] [Zero Val] :
    TransitionSystem Tid (Act VarG VarL Val) (PSOState Tid VarG Val) where
  Tr σ μ σ' := Relation.Comp flPSO (fun τ τ' ↦ PSOActStep τ μ.1 μ.2 τ') σ σ'
  init := PSOInit

theorem tsPSO_T_iff {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z}
    [DecidableEq Tid] [DecidableEq VarG] [Zero Val]
    {t : Tid} {a : Act VarG VarL Val} {σ σ' : PSOState Tid VarG Val} :
    (tsPSO Tid VarG VarL Val).T t a σ σ' ↔
      ∃ σ₁, flPSO σ σ₁ ∧ PSOActStep σ₁ t a σ' := Iff.rfl

theorem tsPSO_init_eq {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z}
    [DecidableEq Tid] [DecidableEq VarG] [Zero Val] :
    (tsPSO Tid VarG VarL Val).init = PSOInit := by rfl

/-! ### Prophetic PSO (PPSO) Semantics and Parameter Instantiations (Section 4) -/

/-- State `σ = (s, wb) ∈ Σ_{PP}` of Prophetic PSO (Section 4, `main.tex:586`):
write buffers store timestamped entries `(v, q) ∈ Val × ℚ`. -/
@[ext]
structure PPState (Tid : Type u) (VarG : Type v) (Val : Type w) where
  /-- Shared memory `s : VarG → Val`. -/
  s : VarG → Val
  /-- Per-thread, per-variable timestamped FIFO write buffers. -/
  wb : Tid → VarG → List (Val × ℚ)

/-- Initial PPSO states `I_{PP}` under the Section 2.1 standing initial-value-0 convention
(`main.tex:142,586`): all variables 0 and all write buffers empty. -/
def PPInit {Tid : Type u} {VarG : Type v} {Val : Type w} [Zero Val] :
    Set (PPState Tid VarG Val) :=
  {σ | (∀ x, σ.s x = 0) ∧ ∀ t x, σ.wb t x = []}

theorem mem_ppInit_iff {Tid : Type u} {VarG : Type v} {Val : Type w} [Zero Val]
    {σ : PPState Tid VarG Val} :
    σ ∈ PPInit ↔ (∀ x, σ.s x = 0) ∧ ∀ t x, σ.wb t x = [] := Iff.rfl

/-- Value observable by thread `t` for variable `x` in PPSO state `σ` (`val_σ(t, x)`,
`main.tex:584`): value of the last entry of `wb^{t,x}` if nonempty, otherwise `s(x)`. -/
def ppVal {Tid : Type u} {VarG : Type v} {Val : Type w}
    (σ : PPState Tid VarG Val) (t : Tid) (x : VarG) : Val :=
  ((σ.wb t x).getLast?.map Prod.fst).getD (σ.s x)

theorem ppVal_of_nil {Tid : Type u} {VarG : Type v} {Val : Type w}
    {σ : PPState Tid VarG Val} {t : Tid} {x : VarG} (h : σ.wb t x = []) :
    ppVal σ t x = σ.s x := by
  simp [ppVal, h]

theorem ppVal_of_append_singleton {Tid : Type u} {VarG : Type v} {Val : Type w}
    {σ : PPState Tid VarG Val} {t : Tid} {x : VarG} {l : List (Val × ℚ)} {v : Val} {q : ℚ}
    (h : σ.wb t x = l ++ [(v, q)]) :
    ppVal σ t x = v := by
  simp [ppVal, h]

theorem ppVal_of_ne_nil {Tid : Type u} {VarG : Type v} {Val : Type w}
    {σ : PPState Tid VarG Val} {t : Tid} {x : VarG} (h : σ.wb t x ≠ []) :
    ppVal σ t x = ((σ.wb t x).getLast h).1 := by
  simp [ppVal, List.getLast?_eq_some_getLast h]

theorem ppVal_congr {Tid : Type u} {VarG : Type v} {Val : Type w}
    {σ₁ σ₂ : PPState Tid VarG Val} {t : Tid} {x : VarG}
    (hs : σ₁.s x = σ₂.s x) (hwb : σ₁.wb t x = σ₂.wb t x) :
    ppVal σ₁ t x = ppVal σ₂ t x := by
  simp [ppVal, hs, hwb]

/-- Freshness condition `fresh_σ(t, x, q)` (Section 4, `main.tex:581`):
no buffer contains timestamp `q`, and every timestamp in `σ.wb t x` is strictly smaller than `q`. -/
def fresh {Tid : Type u} {VarG : Type v} {Val : Type w}
    (σ : PPState Tid VarG Val) (t : Tid) (x : VarG) (q : ℚ) : Prop :=
  (∀ t' x' v', (v', q) ∉ σ.wb t' x') ∧
  (∀ v' q', (v', q') ∈ σ.wb t x → q' < q)

theorem fresh_iff {Tid : Type u} {VarG : Type v} {Val : Type w}
    {σ : PPState Tid VarG Val} {t : Tid} {x : VarG} {q : ℚ} :
    fresh σ t x q ↔
      (∀ t' x' v', (v', q) ∉ σ.wb t' x') ∧
      (∀ v' q', (v', q') ∈ σ.wb t x → q' < q) := Iff.rfl

/-- Next-flush condition `nextFlush_σ(t, x)` (Section 4, `main.tex:583`):
the head entry `(v, q)` of `σ.wb t x` has timestamp `q` strictly smaller than every timestamp
in every other write buffer `(t', x') ≠ (t, x)`. -/
def nextFlush {Tid : Type u} {VarG : Type v} {Val : Type w}
    (σ : PPState Tid VarG Val) (t : Tid) (x : VarG) : Prop :=
  ∃ v q w, σ.wb t x = (v, q) :: w ∧
    ∀ t' x' v' q', (v', q') ∈ σ.wb t' x' → (t' ≠ t ∨ x' ≠ x) → q < q'

theorem nextFlush_iff {Tid : Type u} {VarG : Type v} {Val : Type w}
    {σ : PPState Tid VarG Val} {t : Tid} {x : VarG} :
    nextFlush σ t x ↔
      ∃ v q w, σ.wb t x = (v, q) :: w ∧
        ∀ t' x' v' q', (v', q') ∈ σ.wb t' x' → (t' ≠ t ∨ x' ≠ x) → q < q' := Iff.rfl

/-- Single-step PPSO flush transition `σ ⇝^{flush, t}_{PP} σ'`
(Rule `PP-Flush`, Figure 8, `fig:ppsem`, `main.tex:569-571`). -/
inductive PPFlushStep {Tid : Type u} {VarG : Type v} {Val : Type w}
    [DecidableEq Tid] [DecidableEq VarG] :
    PPState Tid VarG Val → Tid → PPState Tid VarG Val → Prop where
  /-- Flush head `(v, q)` of `σ.wb t x` when `nextFlush σ t x` holds. -/
  | flush {σ : PPState Tid VarG Val} {t : Tid} {x : VarG} {v : Val} {q : ℚ}
      {w : List (Val × ℚ)} :
      σ.wb t x = (v, q) :: w →
      nextFlush σ t x →
      PPFlushStep σ t ⟨Function.update σ.s x v, updateBuf σ.wb t x w⟩

/-- Reflexive-transitive closure of PPSO flushes `FL_{PP} = (⋃_t ⇝^{flush, t}_{PP})*`
(Section 4, `main.tex:586`). -/
def flPP {Tid : Type u} {VarG : Type v} {Val : Type w} [DecidableEq Tid] [DecidableEq VarG] :
    PPState Tid VarG Val → PPState Tid VarG Val → Prop :=
  Relation.ReflTransGen (fun σ σ' ↦ ∃ t, PPFlushStep σ t σ')

theorem flPP_iff {Tid : Type u} {VarG : Type v} {Val : Type w}
    [DecidableEq Tid] [DecidableEq VarG] {σ σ' : PPState Tid VarG Val} :
    flPP σ σ' ↔ Relation.ReflTransGen (fun a b ↦ ∃ t, PPFlushStep a t b) σ σ' := Iff.rfl

theorem flPP_refl {Tid : Type u} {VarG : Type v} {Val : Type w}
    [DecidableEq Tid] [DecidableEq VarG] (σ : PPState Tid VarG Val) :
    flPP σ σ :=
  Relation.ReflTransGen.refl

theorem flPP_trans {Tid : Type u} {VarG : Type v} {Val : Type w}
    [DecidableEq Tid] [DecidableEq VarG] {σ₁ σ₂ σ₃ : PPState Tid VarG Val}
    (h₁ : flPP σ₁ σ₂) (h₂ : flPP σ₂ σ₃) : flPP σ₁ σ₃ :=
  Relation.ReflTransGen.trans h₁ h₂

theorem flPP_single {Tid : Type u} {VarG : Type v} {Val : Type w}
    [DecidableEq Tid] [DecidableEq VarG] {σ σ' : PPState Tid VarG Val} {t : Tid}
    (h : PPFlushStep σ t σ') : flPP σ σ' :=
  Relation.ReflTransGen.single ⟨t, h⟩

/-- Single-step visible PPSO transition `σ ⇝^{a, t}_{PP} σ'`
(Rules `PP-Read`, `PP-Write`, `PP-Fence`, Figure 8, `fig:ppsem`, `main.tex:562-568`). -/
inductive PPActStep {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z}
    [DecidableEq Tid] [DecidableEq VarG] :
    PPState Tid VarG Val → Tid → Act VarG VarL Val → PPState Tid VarG Val → Prop where
  /-- Rule `PP-Read`: read `v = val_σ(t, x)` without changing state. -/
  | read {σ : PPState Tid VarG Val} {t : Tid} {x : VarG} {r : VarL} {v : Val} :
      v = ppVal σ t x →
      PPActStep σ t (.rd x r v) σ
  /-- Rule `PP-Write`: append `(v, q)` to `σ.wb t x` for a fresh timestamp `q`. -/
  | write {σ : PPState Tid VarG Val} {t : Tid} {x : VarG} {v : Val} {q : ℚ} :
      fresh σ t x q →
      PPActStep σ t (.wr x v) ⟨σ.s, updateBuf σ.wb t x (σ.wb t x ++ [(v, q)])⟩
  /-- Rule `PP-Fence`: requires all write buffers of thread `t` to be empty. -/
  | fence {σ : PPState Tid VarG Val} {t : Tid} :
      (∀ x, σ.wb t x = []) →
      PPActStep σ t .fence σ

/-- Raw Prophetic PSO transition system `TS_{PP} = (Act, Σ_{PP}, I_{PP}, T_{PP})`
(Section 4, `main.tex:586`). -/
def tsPP (Tid : Type u) (VarG : Type v) (VarL : Type w) (Val : Type z)
    [DecidableEq Tid] [DecidableEq VarG] [Zero Val] :
    TransitionSystem Tid (Act VarG VarL Val) (PPState Tid VarG Val) where
  Tr σ μ σ' := Relation.Comp flPP (fun τ τ' ↦ PPActStep τ μ.1 μ.2 τ') σ σ'
  init := PPInit

theorem tsPP_T_iff {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z}
    [DecidableEq Tid] [DecidableEq VarG] [Zero Val]
    {t : Tid} {a : Act VarG VarL Val} {σ σ' : PPState Tid VarG Val} :
    (tsPP Tid VarG VarL Val).T t a σ σ' ↔
      ∃ σ₁, flPP σ σ₁ ∧ PPActStep σ₁ t a σ' := Iff.rfl

theorem tsPP_init_eq {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z}
    [DecidableEq Tid] [DecidableEq VarG] [Zero Val] :
    (tsPP Tid VarG VarL Val).init = PPInit := by rfl

/-- Timestamp well-formedness invariant on PPSO states (an inductive invariant of all
reachable states of `tsPP`, generalizing Lemma `lem:bsim`): finitely many nonempty buffers,
strictly increasing timestamps within each buffer, and pairwise disjoint timestamps across
distinct buffers. -/
structure PPWellFormed {Tid : Type u} {VarG : Type v} {Val : Type w}
    (σ : PPState Tid VarG Val) : Prop where
  /-- Only finitely many `(t, x)` write buffers are nonempty. -/
  finite_support : {p : Tid × VarG | σ.wb p.1 p.2 ≠ []}.Finite
  /-- Timestamps in each buffer `σ.wb t x` are strictly increasing. -/
  pairwise_lt : ∀ t x, ((σ.wb t x).map Prod.snd).Pairwise (· < ·)
  /-- Distinct write buffers never share a timestamp. -/
  disjoint_ts : ∀ t₁ x₁ t₂ x₂ v₁ v₂ q,
    (v₁, q) ∈ σ.wb t₁ x₁ → (v₂, q) ∈ σ.wb t₂ x₂ → t₁ = t₂ ∧ x₁ = x₂

/-- Subtype of well-formed PPSO states (containing `PPInit` and closed under `tsPP`). -/
abbrev PPWfState (Tid : Type u) (VarG : Type v) (Val : Type w) :=
  {σ : PPState Tid VarG Val // PPWellFormed σ}

/-- Well-formed Prophetic PSO transition system `tsPPWf` (trace-equivalent to `tsPP` and
`tsPSO`, restricting the state space to timestamp-well-formed states). -/
def tsPPWf (Tid : Type u) (VarG : Type v) (VarL : Type w) (Val : Type z)
    [DecidableEq Tid] [DecidableEq VarG] [Zero Val] :
    TransitionSystem Tid (Act VarG VarL Val) (PPWfState Tid VarG Val) where
  Tr σ μ σ' := (tsPP Tid VarG VarL Val).T μ.1 μ.2 σ.val σ'.val
  init := {σ | σ.val ∈ PPInit}

theorem tsPPWf_T_iff {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z}
    [DecidableEq Tid] [DecidableEq VarG] [Zero Val]
    {t : Tid} {a : Act VarG VarL Val} {σ σ' : PPWfState Tid VarG Val} :
    (tsPPWf Tid VarG VarL Val).T t a σ σ' ↔
      (tsPP Tid VarG VarL Val).T t a σ.val σ'.val := Iff.rfl

theorem tsPPWf_init_iff {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z}
    [DecidableEq Tid] [DecidableEq VarG] [Zero Val] {σ : PPWfState Tid VarG Val} :
    σ ∈ (tsPPWf Tid VarG VarL Val).init ↔ σ.val ∈ PPInit := Iff.rfl

/-- Maximal-timestamp states `maxTS(t, x)` for PPSO (Figure 9, `fig:ppdef`, `main.tex:654-655`):
either `σ.wb t x` is nonempty and its last timestamp is `≥` every timestamp in every buffer for
`x`, or all write buffers for `x` are empty. -/
def maxTS {Tid : Type u} {VarG : Type v} {Val : Type w}
    (t : Tid) (x : VarG) : Set (PPState Tid VarG Val) :=
  {σ | (∃ hne : σ.wb t x ≠ [],
      ∀ t' v' q', (v', q') ∈ σ.wb t' x → q' ≤ ((σ.wb t x).getLast hne).2) ∨
    (∀ t', σ.wb t' x = [])}

theorem mem_maxTS_iff {Tid : Type u} {VarG : Type v} {Val : Type w}
    {t : Tid} {x : VarG} {σ : PPState Tid VarG Val} :
    σ ∈ maxTS t x ↔
      (∃ hne : σ.wb t x ≠ [],
        ∀ t' v' q', (v', q') ∈ σ.wb t' x → q' ≤ ((σ.wb t x).getLast hne).2) ∨
      (∀ t', σ.wb t' x = []) := Iff.rfl

/-- View-maximality parameter `vmax_{PP}(t, a)` for PPSO
(Figure 9, `fig:ppdef`, `main.tex:650-651`). -/
def vmaxPP {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z}
    (t : Tid) (a : Act VarG VarL Val) : Set (PPState Tid VarG Val) :=
  match a with
  | .rd x _ _ => maxTS t x
  | .wr x _ => maxTS t x
  | .fence => Set.univ

@[simp] theorem vmaxPP_rd {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z}
    (t : Tid) (x : VarG) (r : VarL) (v : Val) :
    vmaxPP t (.rd x r v) = maxTS t x := by rfl

@[simp] theorem vmaxPP_wr {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z}
    (t : Tid) (x : VarG) (v : Val) :
    vmaxPP t (.wr x v : Act VarG VarL Val) = maxTS t x := by rfl

@[simp] theorem vmaxPP_fence {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z}
    (t : Tid) :
    vmaxPP t (.fence : Act VarG VarL Val) = Set.univ := by rfl

/-- Well-formed restriction of `vmaxPP` to `PPWfState`. -/
def vmaxPPWf {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z}
    (t : Tid) (a : Act VarG VarL Val) : Set (PPWfState Tid VarG Val) :=
  {σ | σ.val ∈ vmaxPP t a}

theorem mem_vmaxPPWf_iff {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z}
    {t : Tid} {a : Act VarG VarL Val} {σ : PPWfState Tid VarG Val} :
    σ ∈ vmaxPPWf t a ↔ σ.val ∈ vmaxPP t a := Iff.rfl

/-- Literal Figure 9 interference relation `interf_{PP}(t, a)` (`main.tex:652-653`):
`id` on reads/fences, and `T_{PP}(t, a) ⨾ FL_{PP}` on writes. Retained to document the
**SV1**/**RW1** counterexamples in `PPSO.lean`. -/
def interfPPLiteral {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z}
    [DecidableEq Tid] [DecidableEq VarG] [Zero Val]
    (t : Tid) (a : Act VarG VarL Val) :
    PPState Tid VarG Val → PPState Tid VarG Val → Prop :=
  match a with
  | .rd _ _ _ => Eq
  | .fence => Eq
  | .wr x v => Relation.Comp ((tsPP Tid VarG VarL Val).T t (.wr x v)) flPP

theorem interfPPLiteral_wr_iff {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z}
    [DecidableEq Tid] [DecidableEq VarG] [Zero Val]
    {t : Tid} {x : VarG} {v : Val} {σ σ' : PPState Tid VarG Val} :
    interfPPLiteral (VarL := VarL) t (.wr x v) σ σ' ↔
      Relation.Comp ((tsPP Tid VarG VarL Val).T t (.wr x v)) flPP σ σ' := Iff.rfl

/-- Repaired interference relation `interf*_{PP}(t, a)` for PPSO:
`id` on reads/fences, and on `wr(x, v)` either no change, a single `PP-Write` step of `wr(x, v)`
by thread `t`, or an in-place shared-memory overwrite of `x` to `v` with buffers unchanged. -/
def interfPP {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z}
    [DecidableEq Tid] [DecidableEq VarG]
    (t : Tid) (a : Act VarG VarL Val) :
    PPState Tid VarG Val → PPState Tid VarG Val → Prop :=
  match a with
  | .rd _ _ _ => Eq
  | .fence => Eq
  | .wr x v => fun σ σ' ↦
      σ' = σ ∨
      PPActStep (VarL := VarL) σ t (.wr x v) σ' ∨
      (σ'.wb = σ.wb ∧ σ'.s = Function.update σ.s x v)

@[simp] theorem interfPP_rd {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z}
    [DecidableEq Tid] [DecidableEq VarG] (t : Tid) (x : VarG) (r : VarL) (v : Val) :
    interfPP t (.rd x r v) = Eq := by rfl

@[simp] theorem interfPP_fence {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z}
    [DecidableEq Tid] [DecidableEq VarG] (t : Tid) :
    interfPP (VarL := VarL) t (.fence : Act VarG VarL Val) = Eq := by rfl

theorem interfPP_wr_iff {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z}
    [DecidableEq Tid] [DecidableEq VarG]
    {t : Tid} {x : VarG} {v : Val} {σ σ' : PPState Tid VarG Val} :
    interfPP (VarL := VarL) t (.wr x v) σ σ' ↔
      σ' = σ ∨
      PPActStep (VarL := VarL) σ t (.wr x v) σ' ∨
      (σ'.wb = σ.wb ∧ σ'.s = Function.update σ.s x v) := Iff.rfl

/-- Well-formed restriction of `interfPP` to `PPWfState`. -/
def interfPPWf {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z}
    [DecidableEq Tid] [DecidableEq VarG]
    (t : Tid) (a : Act VarG VarL Val) :
    PPWfState Tid VarG Val → PPWfState Tid VarG Val → Prop :=
  fun σ σ' ↦ interfPP t a σ.val σ'.val

theorem interfPPWf_iff {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z}
    [DecidableEq Tid] [DecidableEq VarG]
    {t : Tid} {a : Act VarG VarL Val} {σ σ' : PPWfState Tid VarG Val} :
    interfPPWf t a σ σ' ↔ interfPP t a σ.val σ'.val := Iff.rfl

end Papers.arxiv_2301_07967
