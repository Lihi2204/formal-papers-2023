module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lina Gerlach, Oyendrila Dobe, Erika
   Ábrahám, Ezio Bartocci, Borzoo Bonakdarpour, "Introducing Asynchronicity to Probabilistic
   Hyperproperties", arXiv:2307.05282, https://arxiv.org/abs/2307.05282. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05282.MDP
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Syntax and Semantics of AHyperPCTL and HyperPCTL

This module formalizes the syntax and semantics of Asynchronous HyperPCTL (`AHyperPCTL`,
Sections 3.2–3.3, `main.tex:836-992`) and its synchronous sublogic `HyperPCTL`, together with
the finitary rational-arithmetic fragment used in the undecidability proof (Theorem 1) and the
SMT model checking algorithm (Section 5 and Appendix).

## Main definitions

* `Papers.arxiv_2307_05282.RelOp`: Comparison operators `≤, <, =, ≠, >, ≥`.
* `Papers.arxiv_2307_05282.NQFormula`, `ProbExpr`, `PathFormula`: Non-quantified state
  formulas, probability expressions (with arbitrary `k`-ary operators `f : (Fin k → ℝ) → ℝ`),
  and path formulas (`X`, `U`).
* `Papers.arxiv_2307_05282.AHyperPCTLFormula`, `HyperPCTLFormula`: Intrinsically well-formed
  quantified formulas for AHyperPCTL and HyperPCTL (`main.tex:843-892`).
* `Papers.arxiv_2307_05282.DTMC.satNQ`, `DTMC.evalProbExpr`, `DTMC.satPath`: Semantics of
  non-quantified formulas, probability expressions, and path formulas over any `n`-indexed DTMC.
* `Papers.arxiv_2307_05282.MDP.Satisfies`, `MDP.SatisfiesHyperPCTL`: Model satisfaction
  `M ⊨ φ` (`main.tex:920-992`).
* `Papers.arxiv_2307_05282.RatNQFormula`, `RatProbExpr`, `RatPathFormula`,
  `RatAHyperPCTLFormula`, `RatHyperPCTLFormula`: Finitary rational-arithmetic syntax fragment
  (`c ∈ ℚ`, `+`, `-`, `*`) with canonical semantic-preserving embeddings.

## Main results

* `Papers.arxiv_2307_05282.DTMC.measurableSet_satPath`: Every path formula defines a measurable
  set of infinite paths.
* `Papers.arxiv_2307_05282.DTMC.satNQ_of_map_comp`: Probabilistic bisimulation / lumping
  invariance for all non-quantified formulas and probability expressions.
* `Papers.arxiv_2307_05282.DTMC.satNQ_of_reachable_map_comp`: Reachability-restricted
  bisimulation invariance (used in Lemma 1 to collapse trivial stutter-schedulers).
* `Papers.arxiv_2307_05282.DTMC.evalProbExpr_globally`: Syntactic sugar identity
  `Pr(G φ) = 1 - Pr(F ¬φ)` (`main.tex:892`).
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2307_05282

/-! ### Comparison operators -/

/-- Comparison operators `∼ ∈ {≤, <, =, ≠, >, ≥}` (`main.tex:886`). -/
inductive RelOp where
  | le
  | lt
  | eq
  | ne
  | gt
  | ge
  deriving DecidableEq, Repr

/-- Semantics of comparison operators on `ℝ`. -/
@[expose]
def RelOp.eval : RelOp → ℝ → ℝ → Prop
  | .le, x, y => x ≤ y
  | .lt, x, y => x < y
  | .eq, x, y => x = y
  | .ne, x, y => x ≠ y
  | .gt, x, y => x > y
  | .ge, x, y => x ≥ y

@[simp] theorem RelOp.eval_le (x y : ℝ) : RelOp.eval .le x y ↔ x ≤ y := Iff.rfl
@[simp] theorem RelOp.eval_lt (x y : ℝ) : RelOp.eval .lt x y ↔ x < y := Iff.rfl
@[simp] theorem RelOp.eval_eq (x y : ℝ) : RelOp.eval .eq x y ↔ x = y := Iff.rfl
@[simp] theorem RelOp.eval_ne (x y : ℝ) : RelOp.eval .ne x y ↔ x ≠ y := Iff.rfl
@[simp] theorem RelOp.eval_gt (x y : ℝ) : RelOp.eval .gt x y ↔ x > y := Iff.rfl
@[simp] theorem RelOp.eval_ge (x y : ℝ) : RelOp.eval .ge x y ↔ x ≥ y := Iff.rfl

universe u

/-! ### Section 3.2: Intrinsically Well-Formed Syntax of AHyperPCTL and HyperPCTL -/

mutual
  /-- Non-quantified state formulas `φ^{nq}` over `n` indexed executions (`main.tex:865-871`). -/
  inductive NQFormula (AP : Type u) (n : ℕ) : Type u where
    /-- Logical truth `true`. -/
    | tt : NQFormula AP n
    /-- Indexed atomic proposition `a_i` (`a_{τ̂}` after binding `τ̂` to index `i`). -/
    | atom : AP → Fin n → NQFormula AP n
    /-- Conjunction `φ₁ ∧ φ₂`. -/
    | and : NQFormula AP n → NQFormula AP n → NQFormula AP n
    /-- Negation `¬φ`. -/
    | not : NQFormula AP n → NQFormula AP n
    /-- Probability comparison `e₁ ∼ e₂`. -/
    | rel : RelOp → ProbExpr AP n → ProbExpr AP n → NQFormula AP n

  /-- Probability expressions `φ^{pr}` (`main.tex:874-876, 887`). -/
  inductive ProbExpr (AP : Type u) (n : ℕ) : Type u where
    /-- Path probability operator `P(φ^{path})`. -/
    | prob : PathFormula AP n → ProbExpr AP n
    /-- `k`-ary arithmetic operator `f(e₁, ..., eₖ)` over real probability expressions. -/
    | apply : {k : ℕ} → ((Fin k → ℝ) → ℝ) → (Fin k → ProbExpr AP n) → ProbExpr AP n

  /-- Path formulas `φ^{path}` (`main.tex:879-881`). -/
  inductive PathFormula (AP : Type u) (n : ℕ) : Type u where
    /-- Next operator `X φ`. -/
    | next : NQFormula AP n → PathFormula AP n
    /-- Until operator `φ₁ U φ₂`. -/
    | until : NQFormula AP n → NQFormula AP n → PathFormula AP n
end

/-! #### Syntactic sugar (`main.tex:891-892`) -/

namespace NQFormula

variable {AP : Type*} {n : ℕ}

/-- Logical falsehood `false = ¬true` (`main.tex:891-892`). -/
def ff : NQFormula AP n := .not .tt

/-- Disjunction `φ₁ ∨ φ₂ = ¬(¬φ₁ ∧ ¬φ₂)` (`main.tex:892`). -/
def or (φ₁ φ₂ : NQFormula AP n) : NQFormula AP n := .not (.and (.not φ₁) (.not φ₂))

/-- Implication `φ₁ → φ₂ = ¬(φ₁ ∧ ¬φ₂)` (`main.tex:892`). -/
def imp (φ₁ φ₂ : NQFormula AP n) : NQFormula AP n := .not (.and φ₁ (.not φ₂))

/-- Bi-implication `φ₁ ↔ φ₂ = (φ₁ → φ₂) ∧ (φ₂ → φ₁)`. -/
def iff (φ₁ φ₂ : NQFormula AP n) : NQFormula AP n := .and (imp φ₁ φ₂) (imp φ₂ φ₁)

/-- Finite conjunction over a list of formulas. -/
def listAnd : List (NQFormula AP n) → NQFormula AP n
  | [] => .tt
  | φ :: fs => .and φ (listAnd fs)

/-- Finite disjunction over a list of formulas. -/
def listOr : List (NQFormula AP n) → NQFormula AP n
  | [] => ff
  | φ :: fs => or φ (listOr fs)

end NQFormula

namespace PathFormula

variable {AP : Type*} {n : ℕ}

/-- Eventually operator `F φ = true U φ` (`main.tex:892`). -/
@[expose]
def eventually (φ : NQFormula AP n) : PathFormula AP n := .until .tt φ

end PathFormula

namespace ProbExpr

variable {AP : Type*} {n : ℕ}

/-- Real constant `c` as a `0`-ary arithmetic operator (`main.tex:887`). -/
def const (c : ℝ) : ProbExpr AP n := .apply (k := 0) (fun _ => c) Fin.elim0

/-- Addition `e₁ + e₂` of probability expressions. -/
def add (e₁ e₂ : ProbExpr AP n) : ProbExpr AP n :=
  .apply (k := 2) (fun v => v 0 + v 1) ![e₁, e₂]

/-- Subtraction `e₁ - e₂` of probability expressions. -/
def sub (e₁ e₂ : ProbExpr AP n) : ProbExpr AP n :=
  .apply (k := 2) (fun v => v 0 - v 1) ![e₁, e₂]

/-- Multiplication `e₁ * e₂` of probability expressions. -/
def mul (e₁ e₂ : ProbExpr AP n) : ProbExpr AP n :=
  .apply (k := 2) (fun v => v 0 * v 1) ![e₁, e₂]

/-- Probability of Globally `P(G φ) = 1 - P(F ¬φ)` (`main.tex:892`). -/
def globally (φ : NQFormula AP n) : ProbExpr AP n :=
  sub (const 1) (.prob (PathFormula.eventually (.not φ)))

end ProbExpr

/-! #### Quantifier Prefixes for AHyperPCTL and HyperPCTL -/

/-- Stutter-quantified AHyperPCTL formulas `φ^{st}` (`main.tex:858-862`), with `nState` state
variables in scope and `nStut` stutter-scheduler variables bound so far. -/
inductive StutterFormula (AP : Type*) (nState : ℕ) : ℕ → Type _ where
  /-- Universal stutter-scheduler quantifier `∀ τ̂(ŝ_v) . φ`. -/
  | forallStut {nStut : ℕ} (v : Fin nState) (φ : StutterFormula AP nState (nStut + 1)) :
      StutterFormula AP nState nStut
  /-- Existential stutter-scheduler quantifier `∃ τ̂(ŝ_v) . φ`. -/
  | existsStut {nStut : ℕ} (v : Fin nState) (φ : StutterFormula AP nState (nStut + 1)) :
      StutterFormula AP nState nStut
  /-- Non-quantified body `φ^{nq}` referring to the `nStut` bound stutter variables. -/
  | ofNQ {nStut : ℕ} (φ : NQFormula AP nStut) : StutterFormula AP nState nStut

/-- State-quantified AHyperPCTL formulas `φ^{s}` (`main.tex:851-855`), with `nSched` scheduler
variables in scope and `nState` state variables bound so far. -/
inductive StateFormula (AP : Type*) (nSched : ℕ) : ℕ → Type _ where
  /-- Universal state quantifier `∀ ŝ(σ̂_v) . φ`. -/
  | forallState {nState : ℕ} (v : Fin nSched) (φ : StateFormula AP nSched (nState + 1)) :
      StateFormula AP nSched nState
  /-- Existential state quantifier `∃ ŝ(σ̂_v) . φ`. -/
  | existsState {nState : ℕ} (v : Fin nSched) (φ : StateFormula AP nSched (nState + 1)) :
      StateFormula AP nSched nState
  /-- Transition into stutter-quantified formulas. -/
  | ofStut {nState : ℕ} (φ : StutterFormula AP nState 0) : StateFormula AP nSched nState

/-- Scheduler-quantified AHyperPCTL formulas `φ^{sch}` (`main.tex:845-849`), with `nSched`
scheduler variables bound so far. -/
inductive SchedFormula (AP : Type*) : ℕ → Type _ where
  /-- Universal scheduler quantifier `∀ σ̂ . φ`. -/
  | forallSched {nSched : ℕ} (φ : SchedFormula AP (nSched + 1)) : SchedFormula AP nSched
  /-- Existential scheduler quantifier `∃ σ̂ . φ`. -/
  | existsSched {nSched : ℕ} (φ : SchedFormula AP (nSched + 1)) : SchedFormula AP nSched
  /-- Transition into state-quantified formulas. -/
  | ofState {nSched : ℕ} (φ : StateFormula AP nSched 0) : SchedFormula AP nSched

/-- Well-formed closed AHyperPCTL formulas (`main.tex:890-891`). -/
abbrev AHyperPCTLFormula (AP : Type*) := SchedFormula AP 0

/-- State-quantified synchronous HyperPCTL formulas (`main.tex:838-840, 995-1006`). -/
inductive HyperStateFormula (AP : Type*) (nSched : ℕ) : ℕ → Type _ where
  /-- Universal state quantifier `∀ ŝ(σ̂_v) . φ`. -/
  | forallState {nState : ℕ} (v : Fin nSched) (φ : HyperStateFormula AP nSched (nState + 1)) :
      HyperStateFormula AP nSched nState
  /-- Existential state quantifier `∃ ŝ(σ̂_v) . φ`. -/
  | existsState {nState : ℕ} (v : Fin nSched) (φ : HyperStateFormula AP nSched (nState + 1)) :
      HyperStateFormula AP nSched nState
  /-- Non-quantified body `φ^{nq}` referring directly to the `nState` bound state variables. -/
  | ofNQ {nState : ℕ} (φ : NQFormula AP nState) : HyperStateFormula AP nSched nState

/-- Scheduler-quantified synchronous HyperPCTL formulas. -/
inductive HyperSchedFormula (AP : Type*) : ℕ → Type _ where
  /-- Universal scheduler quantifier `∀ σ̂ . φ`. -/
  | forallSched {nSched : ℕ} (φ : HyperSchedFormula AP (nSched + 1)) : HyperSchedFormula AP nSched
  /-- Existential scheduler quantifier `∃ σ̂ . φ`. -/
  | existsSched {nSched : ℕ} (φ : HyperSchedFormula AP (nSched + 1)) : HyperSchedFormula AP nSched
  /-- Transition into state-quantified formulas. -/
  | ofState {nSched : ℕ} (φ : HyperStateFormula AP nSched 0) : HyperSchedFormula AP nSched

/-- Well-formed closed HyperPCTL formulas. -/
abbrev HyperPCTLFormula (AP : Type*) := HyperSchedFormula AP 0

/-! #### Label mapping along a function `g : AP₁ → AP₂` -/

mutual
  /-- Rename atomic propositions in a non-quantified formula along `g : AP₁ → AP₂`. -/
  def NQFormula.mapAP {AP₁ AP₂ : Type*} {n : ℕ} (g : AP₁ → AP₂) :
      NQFormula AP₁ n → NQFormula AP₂ n
    | .tt => .tt
    | .atom a i => .atom (g a) i
    | .and φ₁ φ₂ => .and (φ₁.mapAP g) (φ₂.mapAP g)
    | .not φ => .not (φ.mapAP g)
    | .rel op e₁ e₂ => .rel op (e₁.mapAP g) (e₂.mapAP g)

  /-- Rename atomic propositions in a probability expression along `g : AP₁ → AP₂`. -/
  def ProbExpr.mapAP {AP₁ AP₂ : Type*} {n : ℕ} (g : AP₁ → AP₂) :
      ProbExpr AP₁ n → ProbExpr AP₂ n
    | .prob ψ => .prob (ψ.mapAP g)
    | .apply f args => .apply f (fun i => (args i).mapAP g)

  /-- Rename atomic propositions in a path formula along `g : AP₁ → AP₂`. -/
  def PathFormula.mapAP {AP₁ AP₂ : Type*} {n : ℕ} (g : AP₁ → AP₂) :
      PathFormula AP₁ n → PathFormula AP₂ n
    | .next φ => .next (φ.mapAP g)
    | .until φ₁ φ₂ => .until (φ₁.mapAP g) (φ₂.mapAP g)
end

/-! ### Section 3.3: Semantics on `n`-Indexed DTMCs (`main.tex:958-992`) -/

namespace DTMC

variable {Ω AP : Type*} {n : ℕ}

mutual
  /-- Satisfaction `D, x ⊨ φ^{nq}` of a non-quantified state formula (`main.tex:959-967`). -/
  def satNQ (D : DTMC Ω (Σ _ : Fin n, AP)) (x : Ω) : NQFormula AP n → Prop
    | .tt => True
    | .atom a i => (⟨i, a⟩ : Σ _ : Fin n, AP) ∈ D.label x
    | .and φ₁ φ₂ => D.satNQ x φ₁ ∧ D.satNQ x φ₂
    | .not φ => ¬ D.satNQ x φ
    | .rel op e₁ e₂ => op.eval (D.evalProbExpr x e₁) (D.evalProbExpr x e₂)

  /-- Real value `⟦φ^{pr}⟧_{D, x}` of a probability expression (`main.tex:971-976`). -/
  def evalProbExpr (D : DTMC Ω (Σ _ : Fin n, AP)) (x : Ω) : ProbExpr AP n → ℝ
    | .prob ψ => D.pathProb x {π | D.satPath π ψ}
    | .apply f args => f (fun j => D.evalProbExpr x (args j))

  /-- Satisfaction `D, π ⊨ φ^{path}` of a path formula (`main.tex:985-991`). -/
  def satPath (D : DTMC Ω (Σ _ : Fin n, AP)) (π : ℕ → Ω) : PathFormula AP n → Prop
    | .next φ => D.satNQ (π 1) φ
    | .until φ₁ φ₂ => ∃ j : ℕ, D.satNQ (π j) φ₂ ∧ ∀ i < j, D.satNQ (π i) φ₁
end

/-! #### Simplification and syntactic-sugar lemmas -/

@[simp]
theorem satNQ_tt (D : DTMC Ω (Σ _ : Fin n, AP)) (x : Ω) : D.satNQ x .tt ↔ True := by
  rw [satNQ]

@[simp]
theorem satNQ_atom (D : DTMC Ω (Σ _ : Fin n, AP)) (x : Ω) (a : AP) (i : Fin n) :
    D.satNQ x (.atom a i) ↔ (⟨i, a⟩ : Σ _ : Fin n, AP) ∈ D.label x := by
  rw [satNQ]

@[simp]
theorem satNQ_and (D : DTMC Ω (Σ _ : Fin n, AP)) (x : Ω) (φ₁ φ₂ : NQFormula AP n) :
    D.satNQ x (.and φ₁ φ₂) ↔ D.satNQ x φ₁ ∧ D.satNQ x φ₂ := by
  rw [satNQ]

@[simp]
theorem satNQ_not (D : DTMC Ω (Σ _ : Fin n, AP)) (x : Ω) (φ : NQFormula AP n) :
    D.satNQ x (.not φ) ↔ ¬ D.satNQ x φ := by
  rw [satNQ]

@[simp]
theorem satNQ_rel (D : DTMC Ω (Σ _ : Fin n, AP)) (x : Ω) (op : RelOp)
    (e₁ e₂ : ProbExpr AP n) :
    D.satNQ x (.rel op e₁ e₂) ↔ op.eval (D.evalProbExpr x e₁) (D.evalProbExpr x e₂) := by
  rw [satNQ]

@[simp]
theorem evalProbExpr_prob (D : DTMC Ω (Σ _ : Fin n, AP)) (x : Ω) (ψ : PathFormula AP n) :
    D.evalProbExpr x (.prob ψ) = D.pathProb x {π | D.satPath π ψ} := by
  rw [evalProbExpr]

@[simp]
theorem evalProbExpr_apply (D : DTMC Ω (Σ _ : Fin n, AP)) (x : Ω) {k : ℕ}
    (f : (Fin k → ℝ) → ℝ) (args : Fin k → ProbExpr AP n) :
    D.evalProbExpr x (.apply f args) = f (fun j => D.evalProbExpr x (args j)) := by
  rw [evalProbExpr]

@[simp]
theorem satPath_next (D : DTMC Ω (Σ _ : Fin n, AP)) (π : ℕ → Ω) (φ : NQFormula AP n) :
    D.satPath π (.next φ) ↔ D.satNQ (π 1) φ := by
  rw [satPath]

theorem satPath_until (D : DTMC Ω (Σ _ : Fin n, AP)) (π : ℕ → Ω) (φ₁ φ₂ : NQFormula AP n) :
    D.satPath π (.until φ₁ φ₂) ↔ ∃ j : ℕ, D.satNQ (π j) φ₂ ∧ ∀ i < j, D.satNQ (π i) φ₁ := by
  rw [satPath]

theorem satPath_until_eq_untilEvent (D : DTMC Ω (Σ _ : Fin n, AP)) (φ₁ φ₂ : NQFormula AP n) :
    {π | D.satPath π (.until φ₁ φ₂)} =
      untilEvent (fun x => D.satNQ x φ₁) (fun x => D.satNQ x φ₂) := by
  ext π
  rw [Set.mem_ofPred_eq, mem_untilEvent_iff, satPath_until]

theorem satPath_eventually_eq_untilEvent (D : DTMC Ω (Σ _ : Fin n, AP)) (φ : NQFormula AP n) :
    {π | D.satPath π (PathFormula.eventually φ)} =
      untilEvent (fun _ => True) (fun x => D.satNQ x φ) := by
  rw [PathFormula.eventually, satPath_until_eq_untilEvent]
  simp only [satNQ_tt]

@[simp]
theorem satNQ_ff (D : DTMC Ω (Σ _ : Fin n, AP)) (x : Ω) : D.satNQ x .ff ↔ False := by
  simp [NQFormula.ff]

@[simp]
theorem satNQ_or (D : DTMC Ω (Σ _ : Fin n, AP)) (x : Ω) (φ₁ φ₂ : NQFormula AP n) :
    D.satNQ x (.or φ₁ φ₂) ↔ D.satNQ x φ₁ ∨ D.satNQ x φ₂ := by
  unfold NQFormula.or
  rw [satNQ_not, satNQ_and, satNQ_not, satNQ_not]
  tauto

@[simp]
theorem satNQ_imp (D : DTMC Ω (Σ _ : Fin n, AP)) (x : Ω) (φ₁ φ₂ : NQFormula AP n) :
    D.satNQ x (.imp φ₁ φ₂) ↔ (D.satNQ x φ₁ → D.satNQ x φ₂) := by
  unfold NQFormula.imp
  rw [satNQ_not, satNQ_and, satNQ_not]
  tauto

theorem satNQ_iff (D : DTMC Ω (Σ _ : Fin n, AP)) (x : Ω) (φ₁ φ₂ : NQFormula AP n) :
    D.satNQ x (.iff φ₁ φ₂) ↔ (D.satNQ x φ₁ ↔ D.satNQ x φ₂) := by
  simp [NQFormula.iff, iff_iff_implies_and_implies]

theorem satNQ_listAnd (D : DTMC Ω (Σ _ : Fin n, AP)) (x : Ω) (fs : List (NQFormula AP n)) :
    D.satNQ x (NQFormula.listAnd fs) ↔ ∀ φ ∈ fs, D.satNQ x φ := by
  induction fs with
  | nil => simp [NQFormula.listAnd]
  | cons φ fs ih => simp [NQFormula.listAnd, ih]

theorem satNQ_listOr (D : DTMC Ω (Σ _ : Fin n, AP)) (x : Ω) (fs : List (NQFormula AP n)) :
    D.satNQ x (NQFormula.listOr fs) ↔ ∃ φ ∈ fs, D.satNQ x φ := by
  induction fs with
  | nil => simp [NQFormula.listOr]
  | cons φ fs ih => simp [NQFormula.listOr, ih]

@[simp]
theorem evalProbExpr_const (D : DTMC Ω (Σ _ : Fin n, AP)) (x : Ω) (c : ℝ) :
    D.evalProbExpr x (.const c) = c := by
  simp [ProbExpr.const]

@[simp]
theorem evalProbExpr_add (D : DTMC Ω (Σ _ : Fin n, AP)) (x : Ω) (e₁ e₂ : ProbExpr AP n) :
    D.evalProbExpr x (.add e₁ e₂) = D.evalProbExpr x e₁ + D.evalProbExpr x e₂ := by
  simp [ProbExpr.add]

@[simp]
theorem evalProbExpr_sub (D : DTMC Ω (Σ _ : Fin n, AP)) (x : Ω) (e₁ e₂ : ProbExpr AP n) :
    D.evalProbExpr x (.sub e₁ e₂) = D.evalProbExpr x e₁ - D.evalProbExpr x e₂ := by
  simp [ProbExpr.sub]

@[simp]
theorem evalProbExpr_mul (D : DTMC Ω (Σ _ : Fin n, AP)) (x : Ω) (e₁ e₂ : ProbExpr AP n) :
    D.evalProbExpr x (.mul e₁ e₂) = D.evalProbExpr x e₁ * D.evalProbExpr x e₂ := by
  simp [ProbExpr.mul]

/-- Every path formula defines a measurable subset of path space `ℕ → Ω`. -/
theorem measurableSet_satPath (D : DTMC Ω (Σ _ : Fin n, AP)) (ψ : PathFormula AP n) :
    @MeasurableSet (ℕ → Ω) (pathMS Ω) {π | D.satPath π ψ} := by
  let _ : MeasurableSpace Ω := ⊤
  cases ψ with
  | next φ =>
    have heq : {π : ℕ → Ω | D.satPath π (.next φ)} =
        (fun π => π 1) ⁻¹' {x | D.satNQ x φ} := by
      ext π; simp
    rw [heq]
    exact MeasurableSet.preimage trivial (measurable_pi_apply 1)
  | «until» φ₁ φ₂ =>
    rw [satPath_until_eq_untilEvent]
    exact measurableSet_untilEvent _ _

/-- Syntactic sugar identity for Globally (`main.tex:892`):
`⟦P(G φ)⟧ = 1 - Pr(F ¬φ) = Pr({π | ∀ j, π j ⊨ φ})`. -/
theorem evalProbExpr_globally (D : DTMC Ω (Σ _ : Fin n, AP)) (x : Ω) (φ : NQFormula AP n) :
    D.evalProbExpr x (ProbExpr.globally φ) = D.pathProb x {π | ∀ j : ℕ, D.satNQ (π j) φ} := by
  let _ : MeasurableSpace Ω := ⊤
  have _ : IsProbabilityMeasure (D.pathMeasure x) := isProbabilityMeasure_pathMeasure D x
  unfold ProbExpr.globally
  rw [evalProbExpr_sub, evalProbExpr_const, evalProbExpr_prob]
  have hcompl : {π : ℕ → Ω | D.satPath π (PathFormula.eventually (.not φ))} =
      {π : ℕ → Ω | ∀ j : ℕ, D.satNQ (π j) φ}ᶜ := by
    ext π
    simp [PathFormula.eventually, satPath_until]
  have hmeasG : MeasurableSet {π : ℕ → Ω | ∀ j : ℕ, D.satNQ (π j) φ} := by
    have heq : {π : ℕ → Ω | ∀ j : ℕ, D.satNQ (π j) φ} =
        ⋂ j : ℕ, (fun π => π j) ⁻¹' {y | D.satNQ y φ} := by
      ext π; simp
    rw [heq]
    exact MeasurableSet.iInter fun j => MeasurableSet.preimage trivial (measurable_pi_apply j)
  rw [hcompl, pathProb_eq_toReal, pathProb_eq_toReal]
  rw [measure_compl hmeasG (measure_ne_top _ _), measure_univ]
  have hle : D.pathMeasure x {π | ∀ j : ℕ, D.satNQ (π j) φ} ≤ 1 :=
    (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  rw [ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top, ENNReal.toReal_one]
  ring

/-- `P(G φ) = 1` holds at `x` iff `φ` holds at every state reachable from `x` (on countable `Ω`). -/
theorem evalProbExpr_globally_eq_one_iff [Countable Ω] (D : DTMC Ω (Σ _ : Fin n, AP))
    (x : Ω) (φ : NQFormula AP n) :
    D.evalProbExpr x (ProbExpr.globally φ) = 1 ↔ ∀ y, D.Reachable x y → D.satNQ y φ := by
  unfold ProbExpr.globally
  rw [evalProbExpr_sub, evalProbExpr_const, evalProbExpr_prob]
  have hiff : (1 - D.pathProb x {π | D.satPath π (PathFormula.eventually (.not φ))} = 1) ↔
      ¬ (0 < D.pathProb x {π | D.satPath π (PathFormula.eventually (.not φ))}) := by
    have hnn := D.pathProb_nonneg x {π | D.satPath π (PathFormula.eventually (.not φ))}
    constructor <;> intro h <;> linarith
  rw [hiff, PathFormula.eventually, satPath_until_eq_untilEvent, D.pathProb_until_pos_iff]
  simp only [satNQ_not, satNQ_tt, implies_true, and_true, not_exists, not_not]
  constructor
  · intro hall y hr
    rw [DTMC.reachable_iff] at hr
    rcases hr with ⟨w, hw⟩
    rw [← hw]
    exact hall w
  · intro hall w
    exact hall (w.states (Fin.last w.len)) ((DTMC.reachable_iff D x _).2 ⟨w, rfl⟩)

/-- `P(X φ) = 0` holds at `x` iff no one-step successor of `x` with positive probability
satisfies `φ`. -/
theorem evalProbExpr_next_eq_zero_iff (D : DTMC Ω (Σ _ : Fin n, AP)) (x : Ω)
    (φ : NQFormula AP n) :
    D.evalProbExpr x (.prob (.next φ)) = 0 ↔ ∀ y, 0 < D.prob x y → ¬ D.satNQ y φ := by
  classical
  let _ : MeasurableSpace Ω := ⊤
  have _ : IsProbabilityMeasure (D.pathMeasure x) := isProbabilityMeasure_pathMeasure D x
  rw [evalProbExpr_prob, pathProb_eq_toReal]
  have hmeas : D.pathMeasure x {π | D.satPath π (.next φ)} ≠ ⊤ := measure_ne_top _ _
  rw [ENNReal.toReal_eq_zero_iff]
  simp only [hmeas, or_false]
  have hset : {π : ℕ → Ω | D.satPath π (.next φ)} = {π : ℕ → Ω | D.satNQ (π 1) φ} := by
    ext π; exact satPath_next D π φ
  rw [hset, DTMC.pathMeasure_next D x (fun y => D.satNQ y φ)]
  constructor
  · intro h y hy hsat
    have hle : (if D.satNQ y φ then D.chain x y else 0) ≤
        ∑' z : Ω, if D.satNQ z φ then D.chain x z else 0 :=
      le_tsum (fun z => if D.satNQ z φ then D.chain x z else 0) y
    rw [h, nonpos_iff_eq_zero] at hle
    simp only [hsat, ↓reduceIte] at hle
    have hpos : D.chain x y ≠ 0 := by
      rw [DTMC.prob_eq_toReal] at hy
      intro hcz
      simp [hcz] at hy
    exact hpos hle
  · intro h
    have hz : ∀ y : Ω, (if D.satNQ y φ then D.chain x y else 0) = 0 := by
      intro y
      by_cases hsat : D.satNQ y φ
      · simp only [hsat, ↓reduceIte]
        by_contra hne
        have hpos : 0 < D.prob x y := by
          rw [DTMC.prob_eq_toReal]
          exact ENNReal.toReal_pos hne ((D.chain x).apply_ne_top y)
        exact h y hpos hsat
      · simp [hsat]
    simp [hz]

/-- `P(X φ) = 1` holds at `x` iff every one-step successor of `x` with positive probability
satisfies `φ`. -/
theorem evalProbExpr_next_eq_one_iff (D : DTMC Ω (Σ _ : Fin n, AP)) (x : Ω)
    (φ : NQFormula AP n) :
    D.evalProbExpr x (.prob (.next φ)) = 1 ↔ ∀ y, 0 < D.prob x y → D.satNQ y φ := by
  let _ : MeasurableSpace Ω := ⊤
  have _ : IsProbabilityMeasure (D.pathMeasure x) := isProbabilityMeasure_pathMeasure D x
  have hcompl : {π : ℕ → Ω | D.satPath π (.next (.not φ))} =
      {π : ℕ → Ω | D.satPath π (.next φ)}ᶜ := by
    ext π; simp
  have hsum : D.evalProbExpr x (.prob (.next φ)) +
      D.evalProbExpr x (.prob (.next (.not φ))) = 1 := by
    rw [evalProbExpr_prob, evalProbExpr_prob, pathProb_eq_toReal, pathProb_eq_toReal, hcompl,
      measure_compl (D.measurableSet_satPath (.next φ)) (measure_ne_top _ _), measure_univ]
    have hle : D.pathMeasure x {π | D.satPath π (.next φ)} ≤ 1 :=
      (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    rw [ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top, ENNReal.toReal_one]
    ring
  have hiff : D.evalProbExpr x (.prob (.next φ)) = 1 ↔
      D.evalProbExpr x (.prob (.next (.not φ))) = 0 := by
    constructor <;> intro h <;> linarith
  rw [hiff, evalProbExpr_next_eq_zero_iff]
  simp only [satNQ_not, not_not]

/-! #### Bisimulation / lumping invariance of `satNQ` and `evalProbExpr` -/

/-- **Global bisimulation / lumping invariance**: if `f : Ω₁ → Ω₂` preserves labels and pushes
every transition distribution of `D₁` to `D₂`, then `D₁` and `D₂` agree on all non-quantified
formulas and probability expressions. -/
theorem satNQ_and_evalProbExpr_of_map_comp {Ω₁ Ω₂ : Type*}
    (D₁ : DTMC Ω₁ (Σ _ : Fin n, AP)) (D₂ : DTMC Ω₂ (Σ _ : Fin n, AP))
    (f : Ω₁ → Ω₂)
    (hlabel : ∀ x, D₁.label x = D₂.label (f x))
    (hchain : ∀ x, (D₁.chain x).map f = D₂.chain (f x)) :
    (∀ (φ : NQFormula AP n) (x : Ω₁), D₁.satNQ x φ ↔ D₂.satNQ (f x) φ) ∧
    (∀ (e : ProbExpr AP n) (x : Ω₁), D₁.evalProbExpr x e = D₂.evalProbExpr (f x) e) ∧
    (∀ (ψ : PathFormula AP n) (π : ℕ → Ω₁),
      D₁.satPath π ψ ↔ D₂.satPath (fun t => f (π t)) ψ) := by
  let P_nq (φ : NQFormula AP n) : Prop := ∀ x : Ω₁, D₁.satNQ x φ ↔ D₂.satNQ (f x) φ
  let P_pr (e : ProbExpr AP n) : Prop := ∀ x : Ω₁, D₁.evalProbExpr x e = D₂.evalProbExpr (f x) e
  let P_pa (ψ : PathFormula AP n) : Prop :=
    ∀ π : ℕ → Ω₁, D₁.satPath π ψ ↔ D₂.satPath (fun t => f (π t)) ψ
  have hrec : (∀ φ, P_nq φ) ∧ (∀ e, P_pr e) ∧ (∀ ψ, P_pa ψ) := by
    refine ⟨?_, ?_, ?_⟩
    · intro φ
      exact @NQFormula.recOn AP n P_nq P_pr P_pa φ
        (fun _ => Iff.rfl)
        (fun a i x => by simp [hlabel x])
        (fun _ _ ih₁ ih₂ x => by simp [ih₁ x, ih₂ x])
        (fun _ ih x => by simp [ih x])
        (fun op _ _ ih₁ ih₂ x => by simp [ih₁ x, ih₂ x])
        (fun ψ ih x => by
          let _ : MeasurableSpace Ω₁ := ⊤
          let _ : MeasurableSpace Ω₂ := ⊤
          simp only [evalProbExpr_prob, pathProb_eq_toReal]
          have hpre : {π : ℕ → Ω₁ | D₁.satPath π ψ} =
              (fun π t => f (π t)) ⁻¹' {π' : ℕ → Ω₂ | D₂.satPath π' ψ} := by
            ext π; exact ih π
          have hm : Measurable (fun (π : ℕ → Ω₁) (t : ℕ) => f (π t)) :=
            measurable_pi_iff.2 fun t => Measurable.of_discrete.comp (measurable_pi_apply t)
          rw [hpre, ← Measure.map_apply hm (D₂.measurableSet_satPath ψ),
            DTMC.pathMeasure_map_comp D₁ D₂ f hchain x])
        (fun fn _ ih x => by
          simp only [evalProbExpr_apply]
          congr 1; funext j; exact ih j x)
        (fun _ ih π => by simpa using ih (π 1))
        (fun _ _ ih₁ ih₂ π => by
          simp only [satPath_until]
          exact exists_congr fun j => and_congr (ih₂ (π j))
            (forall₂_congr fun i _ => ih₁ (π i)))
    · intro e
      exact @ProbExpr.recOn AP n P_nq P_pr P_pa e
        (fun _ => Iff.rfl)
        (fun a i x => by simp [hlabel x])
        (fun _ _ ih₁ ih₂ x => by simp [ih₁ x, ih₂ x])
        (fun _ ih x => by simp [ih x])
        (fun op _ _ ih₁ ih₂ x => by simp [ih₁ x, ih₂ x])
        (fun ψ ih x => by
          let _ : MeasurableSpace Ω₁ := ⊤
          let _ : MeasurableSpace Ω₂ := ⊤
          simp only [evalProbExpr_prob, pathProb_eq_toReal]
          have hpre : {π : ℕ → Ω₁ | D₁.satPath π ψ} =
              (fun π t => f (π t)) ⁻¹' {π' : ℕ → Ω₂ | D₂.satPath π' ψ} := by
            ext π; exact ih π
          have hm : Measurable (fun (π : ℕ → Ω₁) (t : ℕ) => f (π t)) :=
            measurable_pi_iff.2 fun t => Measurable.of_discrete.comp (measurable_pi_apply t)
          rw [hpre, ← Measure.map_apply hm (D₂.measurableSet_satPath ψ),
            DTMC.pathMeasure_map_comp D₁ D₂ f hchain x])
        (fun fn _ ih x => by
          simp only [evalProbExpr_apply]
          congr 1; funext j; exact ih j x)
        (fun _ ih π => by simpa using ih (π 1))
        (fun _ _ ih₁ ih₂ π => by
          simp only [satPath_until]
          exact exists_congr fun j => and_congr (ih₂ (π j))
            (forall₂_congr fun i _ => ih₁ (π i)))
    · intro ψ
      exact @PathFormula.recOn AP n P_nq P_pr P_pa ψ
        (fun _ => Iff.rfl)
        (fun a i x => by simp [hlabel x])
        (fun _ _ ih₁ ih₂ x => by simp [ih₁ x, ih₂ x])
        (fun _ ih x => by simp [ih x])
        (fun op _ _ ih₁ ih₂ x => by simp [ih₁ x, ih₂ x])
        (fun ψ ih x => by
          let _ : MeasurableSpace Ω₁ := ⊤
          let _ : MeasurableSpace Ω₂ := ⊤
          simp only [evalProbExpr_prob, pathProb_eq_toReal]
          have hpre : {π : ℕ → Ω₁ | D₁.satPath π ψ} =
              (fun π t => f (π t)) ⁻¹' {π' : ℕ → Ω₂ | D₂.satPath π' ψ} := by
            ext π; exact ih π
          have hm : Measurable (fun (π : ℕ → Ω₁) (t : ℕ) => f (π t)) :=
            measurable_pi_iff.2 fun t => Measurable.of_discrete.comp (measurable_pi_apply t)
          rw [hpre, ← Measure.map_apply hm (D₂.measurableSet_satPath ψ),
            DTMC.pathMeasure_map_comp D₁ D₂ f hchain x])
        (fun fn _ ih x => by
          simp only [evalProbExpr_apply]
          congr 1; funext j; exact ih j x)
        (fun _ ih π => by simpa using ih (π 1))
        (fun _ _ ih₁ ih₂ π => by
          simp only [satPath_until]
          exact exists_congr fun j => and_congr (ih₂ (π j))
            (forall₂_congr fun i _ => ih₁ (π i)))
  exact hrec

theorem satNQ_of_map_comp {Ω₁ Ω₂ : Type*}
    (D₁ : DTMC Ω₁ (Σ _ : Fin n, AP)) (D₂ : DTMC Ω₂ (Σ _ : Fin n, AP))
    (f : Ω₁ → Ω₂)
    (hlabel : ∀ x, D₁.label x = D₂.label (f x))
    (hchain : ∀ x, (D₁.chain x).map f = D₂.chain (f x))
    (φ : NQFormula AP n) (x : Ω₁) :
    D₁.satNQ x φ ↔ D₂.satNQ (f x) φ :=
  (satNQ_and_evalProbExpr_of_map_comp D₁ D₂ f hlabel hchain).1 φ x

/-- Restricting a DTMC to a transition-closed subset `R : Ω → Prop`. -/
def restrict {R : Ω → Prop} (D : DTMC Ω AP)
    (hclosed : ∀ x y, R x → 0 < D.prob x y → R y) : DTMC {x // R x} AP where
  chain := ⟨fun x =>
    ⟨fun y => D.chain x.1 y.1, by
      have hs := (D.chain x.1).2
      have hsupp : Function.support (fun z => D.chain x.1 z) ⊆ {z | R z} := by
        intro z hz
        have hpos : 0 < D.prob x.1 z := (D.prob_pos_iff x.1 z).2 hz
        exact hclosed x.1 z x.2 hpos
      exact (hasSum_subtype_iff_of_support_subset hsupp).2 hs⟩⟩
  label := fun x => D.label x.1

theorem restrict_map_val {R : Ω → Prop} (D : DTMC Ω AP)
    (hclosed : ∀ x y, R x → 0 < D.prob x y → R y) (x : {x // R x}) :
    ((D.restrict hclosed).chain x).map Subtype.val = D.chain x.1 := by
  ext z
  rw [PMF.map_apply]
  by_cases hz : R z
  · rw [tsum_eq_single ⟨z, hz⟩]
    · simp only [↓reduceIte]
      rfl
    · intro y hy
      split_ifs with heq
      · exact (hy (Subtype.ext heq.symm)).elim
      · rfl
  · have hzero : D.chain x.1 z = 0 := by
      by_contra hne
      exact hz (hclosed x.1 z x.2 ((D.prob_pos_iff x.1 z).2 hne))
    rw [hzero]
    refine tsum_eq_zero_iff.2 fun y => ?_
    split_ifs with heq
    · exact (hz (heq ▸ y.2)).elim
    · rfl

/-- **Reachability-restricted bisimulation invariance**: if `f : Ω₁ → Ω₂` preserves labels and
transition distributions on a transition-closed subset `R : Ω₁ → Prop`, then `D₁` and `D₂`
agree on all non-quantified formulas at every `x` satisfying `R x`. -/
theorem satNQ_of_closed_map_comp {Ω₁ Ω₂ : Type*}
    (D₁ : DTMC Ω₁ (Σ _ : Fin n, AP)) (D₂ : DTMC Ω₂ (Σ _ : Fin n, AP))
    {R : Ω₁ → Prop} (hclosed : ∀ x y, R x → 0 < D₁.prob x y → R y)
    (f : Ω₁ → Ω₂)
    (hlabel : ∀ x, R x → D₁.label x = D₂.label (f x))
    (hchain : ∀ x, R x → (D₁.chain x).map f = D₂.chain (f x))
    (φ : NQFormula AP n) {x : Ω₁} (hx : R x) :
    D₁.satNQ x φ ↔ D₂.satNQ (f x) φ := by
  let Dsub := D₁.restrict hclosed
  have h1 : Dsub.satNQ ⟨x, hx⟩ φ ↔ D₁.satNQ x φ :=
    satNQ_of_map_comp Dsub D₁ Subtype.val (fun _ => rfl) (D₁.restrict_map_val hclosed) φ ⟨x, hx⟩
  have h2 : Dsub.satNQ ⟨x, hx⟩ φ ↔ D₂.satNQ (f x) φ := by
    refine satNQ_of_map_comp Dsub D₂ (fun y => f y.1) (fun y => hlabel y.1 y.2) (fun y => ?_)
      φ ⟨x, hx⟩
    rw [← hchain y.1 y.2, ← D₁.restrict_map_val hclosed y, PMF.map_comp]
    rfl
  exact h1.symm.trans h2

/-- Map-AP invariance: if `D₂` labels states via `g '' D₁.label x` (or preimage of `g` matches),
then `satNQ` of `φ.mapAP g` matches `satNQ` of `φ`. -/
theorem satNQ_mapAP_iff {AP₁ AP₂ : Type*} (D₁ : DTMC Ω (Σ _ : Fin n, AP₁))
    (D₂ : DTMC Ω (Σ _ : Fin n, AP₂)) (g : AP₁ → AP₂)
    (hchain : D₁.chain = D₂.chain)
    (hlabel : ∀ x i a, (⟨i, g a⟩ : Σ _ : Fin n, AP₂) ∈ D₂.label x ↔
      (⟨i, a⟩ : Σ _ : Fin n, AP₁) ∈ D₁.label x) :
    (∀ (φ : NQFormula AP₁ n) (x : Ω), D₂.satNQ x (φ.mapAP g) ↔ D₁.satNQ x φ) ∧
    (∀ (e : ProbExpr AP₁ n) (x : Ω), D₂.evalProbExpr x (e.mapAP g) = D₁.evalProbExpr x e) ∧
    (∀ (ψ : PathFormula AP₁ n) (π : ℕ → Ω), D₂.satPath π (ψ.mapAP g) ↔ D₁.satPath π ψ) := by
  have hpm : ∀ x, D₂.pathMeasure x = D₁.pathMeasure x := by
    intro x
    have hmap := DTMC.pathMeasure_map_comp D₁ D₂ id
      (fun s => by rw [PMF.map_id, hchain]; rfl) x
    let _ : MeasurableSpace Ω := ⊤
    simpa using hmap.symm
  let P_nq (φ : NQFormula AP₁ n) : Prop := ∀ x : Ω, D₂.satNQ x (φ.mapAP g) ↔ D₁.satNQ x φ
  let P_pr (e : ProbExpr AP₁ n) : Prop :=
    ∀ x : Ω, D₂.evalProbExpr x (e.mapAP g) = D₁.evalProbExpr x e
  let P_pa (ψ : PathFormula AP₁ n) : Prop :=
    ∀ π : ℕ → Ω, D₂.satPath π (ψ.mapAP g) ↔ D₁.satPath π ψ
  refine ⟨?_, ?_, ?_⟩
  · intro φ
    exact @NQFormula.recOn AP₁ n P_nq P_pr P_pa φ
      (fun _ => Iff.rfl)
      (fun a i x => by simp [NQFormula.mapAP, hlabel x i a])
      (fun _ _ ih₁ ih₂ x => by simp [NQFormula.mapAP, ih₁ x, ih₂ x])
      (fun _ ih x => by simp [NQFormula.mapAP, ih x])
      (fun op _ _ ih₁ ih₂ x => by simp [NQFormula.mapAP, ih₁ x, ih₂ x])
      (fun ψ ih x => by
        simp only [ProbExpr.mapAP, evalProbExpr_prob, pathProb_eq_toReal, hpm x]
        have hset : {π : ℕ → Ω | D₂.satPath π (ψ.mapAP g)} = {π : ℕ → Ω | D₁.satPath π ψ} := by
          ext π; exact ih π
        rw [hset])
      (fun fn _ ih x => by
        simp only [ProbExpr.mapAP, evalProbExpr_apply]
        congr 1; funext j; exact ih j x)
      (fun _ ih π => by simpa [PathFormula.mapAP] using ih (π 1))
      (fun _ _ ih₁ ih₂ π => by
        simp only [PathFormula.mapAP, satPath_until]
        exact exists_congr fun j => and_congr (ih₂ (π j)) (forall₂_congr fun i _ => ih₁ (π i)))
  · intro e
    exact @ProbExpr.recOn AP₁ n P_nq P_pr P_pa e
      (fun _ => Iff.rfl)
      (fun a i x => by simp [NQFormula.mapAP, hlabel x i a])
      (fun _ _ ih₁ ih₂ x => by simp [NQFormula.mapAP, ih₁ x, ih₂ x])
      (fun _ ih x => by simp [NQFormula.mapAP, ih x])
      (fun op _ _ ih₁ ih₂ x => by simp [NQFormula.mapAP, ih₁ x, ih₂ x])
      (fun ψ ih x => by
        simp only [ProbExpr.mapAP, evalProbExpr_prob, pathProb_eq_toReal, hpm x]
        have hset : {π : ℕ → Ω | D₂.satPath π (ψ.mapAP g)} = {π : ℕ → Ω | D₁.satPath π ψ} := by
          ext π; exact ih π
        rw [hset])
      (fun fn _ ih x => by
        simp only [ProbExpr.mapAP, evalProbExpr_apply]
        congr 1; funext j; exact ih j x)
      (fun _ ih π => by simpa [PathFormula.mapAP] using ih (π 1))
      (fun _ _ ih₁ ih₂ π => by
        simp only [PathFormula.mapAP, satPath_until]
        exact exists_congr fun j => and_congr (ih₂ (π j)) (forall₂_congr fun i _ => ih₁ (π i)))
  · intro ψ
    exact @PathFormula.recOn AP₁ n P_nq P_pr P_pa ψ
      (fun _ => Iff.rfl)
      (fun a i x => by simp [NQFormula.mapAP, hlabel x i a])
      (fun _ _ ih₁ ih₂ x => by simp [NQFormula.mapAP, ih₁ x, ih₂ x])
      (fun _ ih x => by simp [NQFormula.mapAP, ih x])
      (fun op _ _ ih₁ ih₂ x => by simp [NQFormula.mapAP, ih₁ x, ih₂ x])
      (fun ψ ih x => by
        simp only [ProbExpr.mapAP, evalProbExpr_prob, pathProb_eq_toReal, hpm x]
        have hset : {π : ℕ → Ω | D₂.satPath π (ψ.mapAP g)} = {π : ℕ → Ω | D₁.satPath π ψ} := by
          ext π; exact ih π
        rw [hset])
      (fun fn _ ih x => by
        simp only [ProbExpr.mapAP, evalProbExpr_apply]
        congr 1; funext j; exact ih j x)
      (fun _ ih π => by simpa [PathFormula.mapAP] using ih (π 1))
      (fun _ _ ih₁ ih₂ π => by
        simp only [PathFormula.mapAP, satPath_until]
        exact exists_congr fun j => and_congr (ih₂ (π j)) (forall₂_congr fun i _ => ih₁ (π i)))

end DTMC

/-! ### Quantified Semantics for AHyperPCTL and HyperPCTL (`main.tex:920-957`) -/

namespace MDP

variable {S AP Act : Type*} [Fintype S] [Nonempty S] [Fintype Act] [Nonempty Act]

/-- One bound experiment `(σ, τ, (q, q^ε, s))` in the evaluation context of an AHyperPCTL
formula (`main.tex:912-916`). -/
structure Experiment (M : MDP S AP Act) where
  /-- Scheduler assigned to this experiment. -/
  sched : Scheduler.{0} M
  /-- Stutter-scheduler assigned to this experiment. -/
  stut : StutterScheduler.{0} M
  /-- Current state `(q, q^ε, s)` in `M^{sched, stut}`. -/
  state : sched.Mode × stut.Mode × S

/-- One bound experiment `(σ, (q, s))` in the evaluation context of a synchronous HyperPCTL
formula. -/
structure HyperExperiment (M : MDP S AP Act) where
  /-- Scheduler assigned to this experiment. -/
  sched : Scheduler.{0} M
  /-- Current state `(q, s)` in `M^{sched}`. -/
  state : sched.Mode × S

/-- Semantics of stutter-quantified AHyperPCTL formulas (`main.tex:946-956`), quantifying over
fair stutter-schedulers (`main.tex:918`). -/
def satStutter (M : MDP S AP Act) {nState : ℕ} (sEnv : Fin nState → Scheduler.{0} M × S) :
    ∀ {nStut : ℕ}, (Fin nStut → Experiment M) → StutterFormula AP nState nStut → Prop
  | _, exps, .forallStut v φ =>
    ∀ τ : StutterScheduler.{0} M, M.isFairStutter (sEnv v).1 τ →
      M.satStutter sEnv
        (Fin.snoc exps ⟨(sEnv v).1, τ, ((sEnv v).1.init (sEnv v).2, τ.init (sEnv v).2, (sEnv v).2)⟩)
        φ
  | _, exps, .existsStut v φ =>
    ∃ τ : StutterScheduler.{0} M, M.isFairStutter (sEnv v).1 τ ∧
      M.satStutter sEnv
        (Fin.snoc exps ⟨(sEnv v).1, τ, ((sEnv v).1.init (sEnv v).2, τ.init (sEnv v).2, (sEnv v).2)⟩)
        φ
  | _, exps, .ofNQ φ =>
    (M.inducedProductDTMC (fun i => (exps i).sched) (fun i => (exps i).stut)).satNQ
      (fun i => (exps i).state) φ

/-- Semantics of state-quantified AHyperPCTL formulas (`main.tex:940-944`). -/
def satState (M : MDP S AP Act) {nSched : ℕ} (σEnv : Fin nSched → Scheduler.{0} M) :
    ∀ {nState : ℕ}, (Fin nState → Scheduler.{0} M × S) → StateFormula AP nSched nState → Prop
  | _, sEnv, .forallState v φ =>
    ∀ s : S, M.satState σEnv (Fin.snoc sEnv (σEnv v, s)) φ
  | _, sEnv, .existsState v φ =>
    ∃ s : S, M.satState σEnv (Fin.snoc sEnv (σEnv v, s)) φ
  | _, sEnv, .ofStut φ =>
    M.satStutter sEnv Fin.elim0 φ

/-- Semantics of scheduler-quantified AHyperPCTL formulas (`main.tex:933-937`). -/
def satSched (M : MDP S AP Act) :
    ∀ {nSched : ℕ}, (Fin nSched → Scheduler.{0} M) → SchedFormula AP nSched → Prop
  | _, σEnv, .forallSched φ =>
    ∀ σ : Scheduler.{0} M, M.satSched (Fin.snoc σEnv σ) φ
  | _, σEnv, .existsSched φ =>
    ∃ σ : Scheduler.{0} M, M.satSched (Fin.snoc σEnv σ) φ
  | _, σEnv, .ofState φ =>
    M.satState σEnv Fin.elim0 φ

/-- **AHyperPCTL satisfaction** `M ⊨ φ` (`main.tex:920-921`). -/
def Satisfies (M : MDP S AP Act) (φ : AHyperPCTLFormula AP) : Prop :=
  M.satSched Fin.elim0 φ

/-- Semantics of state-quantified synchronous HyperPCTL formulas. -/
def satHyperState (M : MDP S AP Act) {nSched : ℕ} (σEnv : Fin nSched → Scheduler.{0} M) :
    ∀ {nState : ℕ}, (Fin nState → HyperExperiment M) → HyperStateFormula AP nSched nState → Prop
  | _, exps, .forallState v φ =>
    ∀ s : S, M.satHyperState σEnv (Fin.snoc exps ⟨σEnv v, ((σEnv v).init s, s)⟩) φ
  | _, exps, .existsState v φ =>
    ∃ s : S, M.satHyperState σEnv (Fin.snoc exps ⟨σEnv v, ((σEnv v).init s, s)⟩) φ
  | _, exps, .ofNQ φ =>
    (M.hyperInducedProductDTMC (fun i => (exps i).sched)).satNQ (fun i => (exps i).state) φ

/-- Semantics of scheduler-quantified synchronous HyperPCTL formulas. -/
def satHyperSched (M : MDP S AP Act) :
    ∀ {nSched : ℕ}, (Fin nSched → Scheduler.{0} M) → HyperSchedFormula AP nSched → Prop
  | _, σEnv, .forallSched φ =>
    ∀ σ : Scheduler.{0} M, M.satHyperSched (Fin.snoc σEnv σ) φ
  | _, σEnv, .existsSched φ =>
    ∃ σ : Scheduler.{0} M, M.satHyperSched (Fin.snoc σEnv σ) φ
  | _, σEnv, .ofState φ =>
    M.satHyperState σEnv Fin.elim0 φ

/-- **HyperPCTL satisfaction** `M ⊨_{HyperPCTL} φ`. -/
def SatisfiesHyperPCTL (M : MDP S AP Act) (φ : HyperPCTLFormula AP) : Prop :=
  M.satHyperSched Fin.elim0 φ

theorem satStutter_forallStut (M : MDP S AP Act) {nState nStut : ℕ}
    (sEnv : Fin nState → Scheduler.{0} M × S) (exps : Fin nStut → Experiment M)
    (v : Fin nState) (φ : StutterFormula AP nState (nStut + 1)) :
    M.satStutter sEnv exps (.forallStut v φ) ↔
      ∀ τ : StutterScheduler.{0} M, M.isFairStutter (sEnv v).1 τ →
        M.satStutter sEnv
          (Fin.snoc exps
            ⟨(sEnv v).1, τ, ((sEnv v).1.init (sEnv v).2, τ.init (sEnv v).2, (sEnv v).2)⟩)
          φ := by
  rw [satStutter]

theorem satStutter_existsStut (M : MDP S AP Act) {nState nStut : ℕ}
    (sEnv : Fin nState → Scheduler.{0} M × S) (exps : Fin nStut → Experiment M)
    (v : Fin nState) (φ : StutterFormula AP nState (nStut + 1)) :
    M.satStutter sEnv exps (.existsStut v φ) ↔
      ∃ τ : StutterScheduler.{0} M, M.isFairStutter (sEnv v).1 τ ∧
        M.satStutter sEnv
          (Fin.snoc exps
            ⟨(sEnv v).1, τ, ((sEnv v).1.init (sEnv v).2, τ.init (sEnv v).2, (sEnv v).2)⟩)
          φ := by
  rw [satStutter]

theorem satStutter_ofNQ (M : MDP S AP Act) {nState nStut : ℕ}
    (sEnv : Fin nState → Scheduler.{0} M × S) (exps : Fin nStut → Experiment M)
    (φ : NQFormula AP nStut) :
    M.satStutter sEnv exps (.ofNQ φ) ↔
      (M.inducedProductDTMC (fun i => (exps i).sched) (fun i => (exps i).stut)).satNQ
        (fun i => (exps i).state) φ := by
  rw [satStutter]

theorem satState_forallState (M : MDP S AP Act) {nSched nState : ℕ}
    (σEnv : Fin nSched → Scheduler.{0} M) (sEnv : Fin nState → Scheduler.{0} M × S)
    (v : Fin nSched) (φ : StateFormula AP nSched (nState + 1)) :
    M.satState σEnv sEnv (.forallState v φ) ↔
      ∀ s : S, M.satState σEnv (Fin.snoc sEnv (σEnv v, s)) φ := by
  rw [satState]

theorem satState_existsState (M : MDP S AP Act) {nSched nState : ℕ}
    (σEnv : Fin nSched → Scheduler.{0} M) (sEnv : Fin nState → Scheduler.{0} M × S)
    (v : Fin nSched) (φ : StateFormula AP nSched (nState + 1)) :
    M.satState σEnv sEnv (.existsState v φ) ↔
      ∃ s : S, M.satState σEnv (Fin.snoc sEnv (σEnv v, s)) φ := by
  rw [satState]

theorem satState_ofStut (M : MDP S AP Act) {nSched nState : ℕ}
    (σEnv : Fin nSched → Scheduler.{0} M) (sEnv : Fin nState → Scheduler.{0} M × S)
    (φ : StutterFormula AP nState 0) :
    M.satState σEnv sEnv (.ofStut φ) ↔ M.satStutter sEnv Fin.elim0 φ := by
  rw [satState]

theorem satSched_forallSched (M : MDP S AP Act) {nSched : ℕ}
    (σEnv : Fin nSched → Scheduler.{0} M) (φ : SchedFormula AP (nSched + 1)) :
    M.satSched σEnv (.forallSched φ) ↔ ∀ σ : Scheduler.{0} M, M.satSched (Fin.snoc σEnv σ) φ := by
  rw [satSched]

theorem satSched_existsSched (M : MDP S AP Act) {nSched : ℕ}
    (σEnv : Fin nSched → Scheduler.{0} M) (φ : SchedFormula AP (nSched + 1)) :
    M.satSched σEnv (.existsSched φ) ↔ ∃ σ : Scheduler.{0} M, M.satSched (Fin.snoc σEnv σ) φ := by
  rw [satSched]

theorem satSched_ofState (M : MDP S AP Act) {nSched : ℕ}
    (σEnv : Fin nSched → Scheduler.{0} M) (φ : StateFormula AP nSched 0) :
    M.satSched σEnv (.ofState φ) ↔ M.satState σEnv Fin.elim0 φ := by
  rw [satSched]

theorem satisfies_iff (M : MDP S AP Act) (φ : AHyperPCTLFormula AP) :
    M.Satisfies φ ↔ M.satSched Fin.elim0 φ := by
  unfold Satisfies; rfl

theorem satHyperState_forallState (M : MDP S AP Act) {nSched nState : ℕ}
    (σEnv : Fin nSched → Scheduler.{0} M) (exps : Fin nState → HyperExperiment M)
    (v : Fin nSched) (φ : HyperStateFormula AP nSched (nState + 1)) :
    M.satHyperState σEnv exps (.forallState v φ) ↔
      ∀ s : S, M.satHyperState σEnv (Fin.snoc exps ⟨σEnv v, ((σEnv v).init s, s)⟩) φ := by
  rw [satHyperState]

theorem satHyperState_existsState (M : MDP S AP Act) {nSched nState : ℕ}
    (σEnv : Fin nSched → Scheduler.{0} M) (exps : Fin nState → HyperExperiment M)
    (v : Fin nSched) (φ : HyperStateFormula AP nSched (nState + 1)) :
    M.satHyperState σEnv exps (.existsState v φ) ↔
      ∃ s : S, M.satHyperState σEnv (Fin.snoc exps ⟨σEnv v, ((σEnv v).init s, s)⟩) φ := by
  rw [satHyperState]

theorem satHyperState_ofNQ (M : MDP S AP Act) {nSched nState : ℕ}
    (σEnv : Fin nSched → Scheduler.{0} M) (exps : Fin nState → HyperExperiment M)
    (φ : NQFormula AP nState) :
    M.satHyperState σEnv exps (.ofNQ φ) ↔
      (M.hyperInducedProductDTMC (fun i => (exps i).sched)).satNQ (fun i => (exps i).state) φ := by
  rw [satHyperState]

theorem satHyperSched_forallSched (M : MDP S AP Act) {nSched : ℕ}
    (σEnv : Fin nSched → Scheduler.{0} M) (φ : HyperSchedFormula AP (nSched + 1)) :
    M.satHyperSched σEnv (.forallSched φ) ↔
      ∀ σ : Scheduler.{0} M, M.satHyperSched (Fin.snoc σEnv σ) φ := by
  rw [satHyperSched]

theorem satHyperSched_existsSched (M : MDP S AP Act) {nSched : ℕ}
    (σEnv : Fin nSched → Scheduler.{0} M) (φ : HyperSchedFormula AP (nSched + 1)) :
    M.satHyperSched σEnv (.existsSched φ) ↔
      ∃ σ : Scheduler.{0} M, M.satHyperSched (Fin.snoc σEnv σ) φ := by
  rw [satHyperSched]

theorem satHyperSched_ofState (M : MDP S AP Act) {nSched : ℕ}
    (σEnv : Fin nSched → Scheduler.{0} M) (φ : HyperStateFormula AP nSched 0) :
    M.satHyperSched σEnv (.ofState φ) ↔ M.satHyperState σEnv Fin.elim0 φ := by
  rw [satHyperSched]

theorem satisfiesHyperPCTL_iff (M : MDP S AP Act) (φ : HyperPCTLFormula AP) :
    M.SatisfiesHyperPCTL φ ↔ M.satHyperSched Fin.elim0 φ := by
  unfold SatisfiesHyperPCTL; rfl

end MDP

/-! ### Finitary Rational-Arithmetic Fragment (Theorem 1 & Section 5) -/

mutual
  /-- Non-quantified formulas in the rational-arithmetic fragment (`c ∈ ℚ, +, -, *`). -/
  inductive RatNQFormula (AP : Type u) (n : ℕ) : Type u where
    | tt : RatNQFormula AP n
    | atom : AP → Fin n → RatNQFormula AP n
    | and : RatNQFormula AP n → RatNQFormula AP n → RatNQFormula AP n
    | not : RatNQFormula AP n → RatNQFormula AP n
    | rel : RelOp → RatProbExpr AP n → RatProbExpr AP n → RatNQFormula AP n
    deriving DecidableEq

  /-- Rational-arithmetic probability expressions (`Alg. 3`, `main.tex:1493-1499`). -/
  inductive RatProbExpr (AP : Type u) (n : ℕ) : Type u where
    | prob : RatPathFormula AP n → RatProbExpr AP n
    | const : ℚ → RatProbExpr AP n
    | add : RatProbExpr AP n → RatProbExpr AP n → RatProbExpr AP n
    | sub : RatProbExpr AP n → RatProbExpr AP n → RatProbExpr AP n
    | mul : RatProbExpr AP n → RatProbExpr AP n → RatProbExpr AP n
    deriving DecidableEq

  /-- Path formulas in the rational-arithmetic fragment. -/
  inductive RatPathFormula (AP : Type u) (n : ℕ) : Type u where
    | next : RatNQFormula AP n → RatPathFormula AP n
    | until : RatNQFormula AP n → RatNQFormula AP n → RatPathFormula AP n
    deriving DecidableEq
end

mutual
  /-- Canonical embedding of `RatNQFormula` into `NQFormula`. -/
  def RatNQFormula.toNQ {AP : Type*} {n : ℕ} : RatNQFormula AP n → NQFormula AP n
    | .tt => .tt
    | .atom a i => .atom a i
    | .and φ₁ φ₂ => .and φ₁.toNQ φ₂.toNQ
    | .not φ => .not φ.toNQ
    | .rel op e₁ e₂ => .rel op e₁.toProbExpr e₂.toProbExpr

  /-- Canonical embedding of `RatProbExpr` into `ProbExpr`. -/
  def RatProbExpr.toProbExpr {AP : Type*} {n : ℕ} : RatProbExpr AP n → ProbExpr AP n
    | .prob ψ => .prob ψ.toPathFormula
    | .const q => .const (q : ℝ)
    | .add e₁ e₂ => .add e₁.toProbExpr e₂.toProbExpr
    | .sub e₁ e₂ => .sub e₁.toProbExpr e₂.toProbExpr
    | .mul e₁ e₂ => .mul e₁.toProbExpr e₂.toProbExpr

  /-- Canonical embedding of `RatPathFormula` into `PathFormula`. -/
  def RatPathFormula.toPathFormula {AP : Type*} {n : ℕ} :
      RatPathFormula AP n → PathFormula AP n
    | .next φ => .next φ.toNQ
    | .until φ₁ φ₂ => .until φ₁.toNQ φ₂.toNQ
end

/-- Rational-arithmetic stutter-quantified AHyperPCTL formulas. -/
inductive RatStutterFormula (AP : Type*) (nState : ℕ) : ℕ → Type _ where
  | forallStut {nStut : ℕ} (v : Fin nState) (φ : RatStutterFormula AP nState (nStut + 1)) :
      RatStutterFormula AP nState nStut
  | existsStut {nStut : ℕ} (v : Fin nState) (φ : RatStutterFormula AP nState (nStut + 1)) :
      RatStutterFormula AP nState nStut
  | ofNQ {nStut : ℕ} (φ : RatNQFormula AP nStut) : RatStutterFormula AP nState nStut

/-- Rational-arithmetic state-quantified AHyperPCTL formulas. -/
inductive RatStateFormula (AP : Type*) (nSched : ℕ) : ℕ → Type _ where
  | forallState {nState : ℕ} (v : Fin nSched) (φ : RatStateFormula AP nSched (nState + 1)) :
      RatStateFormula AP nSched nState
  | existsState {nState : ℕ} (v : Fin nSched) (φ : RatStateFormula AP nSched (nState + 1)) :
      RatStateFormula AP nSched nState
  | ofStut {nState : ℕ} (φ : RatStutterFormula AP nState 0) : RatStateFormula AP nSched nState

/-- Rational-arithmetic scheduler-quantified AHyperPCTL formulas. -/
inductive RatSchedFormula (AP : Type*) : ℕ → Type _ where
  | forallSched {nSched : ℕ} (φ : RatSchedFormula AP (nSched + 1)) : RatSchedFormula AP nSched
  | existsSched {nSched : ℕ} (φ : RatSchedFormula AP (nSched + 1)) : RatSchedFormula AP nSched
  | ofState {nSched : ℕ} (φ : RatStateFormula AP nSched 0) : RatSchedFormula AP nSched

/-- Closed rational-arithmetic AHyperPCTL formulas. -/
abbrev RatAHyperPCTLFormula (AP : Type*) := RatSchedFormula AP 0

/-- Embed `RatStutterFormula` into `StutterFormula`. -/
def RatStutterFormula.toStutter {AP : Type*} {nState nStut : ℕ} :
    RatStutterFormula AP nState nStut → StutterFormula AP nState nStut
  | .forallStut v φ => .forallStut v φ.toStutter
  | .existsStut v φ => .existsStut v φ.toStutter
  | .ofNQ φ => .ofNQ φ.toNQ

/-- Embed `RatStateFormula` into `StateFormula`. -/
def RatStateFormula.toState {AP : Type*} {nSched nState : ℕ} :
    RatStateFormula AP nSched nState → StateFormula AP nSched nState
  | .forallState v φ => .forallState v φ.toState
  | .existsState v φ => .existsState v φ.toState
  | .ofStut φ => .ofStut φ.toStutter

/-- Embed `RatSchedFormula` into `SchedFormula`. -/
def RatSchedFormula.toSched {AP : Type*} {nSched : ℕ} :
    RatSchedFormula AP nSched → SchedFormula AP nSched
  | .forallSched φ => .forallSched φ.toSched
  | .existsSched φ => .existsSched φ.toSched
  | .ofState φ => .ofState φ.toState

/-- Embed `RatAHyperPCTLFormula` into `AHyperPCTLFormula`. -/
abbrev RatAHyperPCTLFormula.toAHyperPCTL {AP : Type*} (φ : RatAHyperPCTLFormula AP) :
    AHyperPCTLFormula AP :=
  φ.toSched

/-- Rational-arithmetic state-quantified HyperPCTL formulas. -/
inductive RatHyperStateFormula (AP : Type*) (nSched : ℕ) : ℕ → Type _ where
  | forallState {nState : ℕ} (v : Fin nSched) (φ : RatHyperStateFormula AP nSched (nState + 1)) :
      RatHyperStateFormula AP nSched nState
  | existsState {nState : ℕ} (v : Fin nSched) (φ : RatHyperStateFormula AP nSched (nState + 1)) :
      RatHyperStateFormula AP nSched nState
  | ofNQ {nState : ℕ} (φ : RatNQFormula AP nState) : RatHyperStateFormula AP nSched nState

/-- Rational-arithmetic scheduler-quantified HyperPCTL formulas. -/
inductive RatHyperSchedFormula (AP : Type*) : ℕ → Type _ where
  | forallSched {nSched : ℕ} (φ : RatHyperSchedFormula AP (nSched + 1)) :
      RatHyperSchedFormula AP nSched
  | existsSched {nSched : ℕ} (φ : RatHyperSchedFormula AP (nSched + 1)) :
      RatHyperSchedFormula AP nSched
  | ofState {nSched : ℕ} (φ : RatHyperStateFormula AP nSched 0) :
      RatHyperSchedFormula AP nSched

/-- Closed rational-arithmetic HyperPCTL formulas. -/
abbrev RatHyperPCTLFormula (AP : Type*) := RatHyperSchedFormula AP 0

/-- Embed `RatHyperStateFormula` into `HyperStateFormula`. -/
def RatHyperStateFormula.toHyperState {AP : Type*} {nSched nState : ℕ} :
    RatHyperStateFormula AP nSched nState → HyperStateFormula AP nSched nState
  | .forallState v φ => .forallState v φ.toHyperState
  | .existsState v φ => .existsState v φ.toHyperState
  | .ofNQ φ => .ofNQ φ.toNQ

/-- Embed `RatHyperSchedFormula` into `HyperSchedFormula`. -/
def RatHyperSchedFormula.toHyperSched {AP : Type*} {nSched : ℕ} :
    RatHyperSchedFormula AP nSched → HyperSchedFormula AP nSched
  | .forallSched φ => .forallSched φ.toHyperSched
  | .existsSched φ => .existsSched φ.toHyperSched
  | .ofState φ => .ofState φ.toHyperState

/-- Embed `RatHyperPCTLFormula` into `HyperPCTLFormula`. -/
abbrev RatHyperPCTLFormula.toHyperPCTL {AP : Type*} (φ : RatHyperPCTLFormula AP) :
    HyperPCTLFormula AP :=
  φ.toHyperSched

namespace RatNQFormula

variable {AP : Type*} {n : ℕ}

/-- Disjunction in `RatNQFormula`. -/
@[expose] def or (φ₁ φ₂ : RatNQFormula AP n) : RatNQFormula AP n := .not (.and (.not φ₁) (.not φ₂))

/-- Implication in `RatNQFormula`. -/
@[expose] def imp (φ₁ φ₂ : RatNQFormula AP n) : RatNQFormula AP n := .not (.and φ₁ (.not φ₂))

/-- Finite conjunction in `RatNQFormula`. -/
@[expose] def listAnd : List (RatNQFormula AP n) → RatNQFormula AP n
  | [] => .tt
  | φ :: fs => .and φ (listAnd fs)

/-- Probability of Globally `1 - P(true U ¬φ)` in `RatProbExpr`. -/
@[expose] def probGlobally (φ : RatNQFormula AP n) : RatProbExpr AP n :=
  .sub (.const 1) (.prob (.until .tt (.not φ)))

@[simp]
theorem listAnd_nil : listAnd ([] : List (RatNQFormula AP n)) = .tt := rfl

@[simp]
theorem listAnd_cons (φ : RatNQFormula AP n) (fs : List (RatNQFormula AP n)) :
    listAnd (φ :: fs) = .and φ (listAnd fs) := rfl

@[simp]
theorem toNQ_or (φ₁ φ₂ : RatNQFormula AP n) :
    (or φ₁ φ₂).toNQ = NQFormula.or φ₁.toNQ φ₂.toNQ := by
  simp [or, RatNQFormula.toNQ, NQFormula.or]

@[simp]
theorem toNQ_imp (φ₁ φ₂ : RatNQFormula AP n) :
    (imp φ₁ φ₂).toNQ = NQFormula.imp φ₁.toNQ φ₂.toNQ := by
  simp [imp, RatNQFormula.toNQ, NQFormula.imp]

@[simp]
theorem toNQ_listAnd (fs : List (RatNQFormula AP n)) :
    (listAnd fs).toNQ = NQFormula.listAnd (fs.map RatNQFormula.toNQ) := by
  induction fs with
  | nil => rfl
  | cons φ fs ih => simp [listAnd, RatNQFormula.toNQ, NQFormula.listAnd, ih]

@[simp]
theorem toProbExpr_probGlobally (φ : RatNQFormula AP n) :
    (probGlobally φ).toProbExpr = ProbExpr.globally φ.toNQ := by
  simp [probGlobally, RatProbExpr.toProbExpr, RatPathFormula.toPathFormula, RatNQFormula.toNQ,
    ProbExpr.globally, PathFormula.eventually]

end RatNQFormula

mutual
  /-- Rename atomic propositions in `RatNQFormula` along `g : AP₁ → AP₂`. -/
  @[expose] def RatNQFormula.mapAP {AP₁ AP₂ : Type*} {n : ℕ} (g : AP₁ → AP₂) :
      RatNQFormula AP₁ n → RatNQFormula AP₂ n
    | .tt => .tt
    | .atom a i => .atom (g a) i
    | .and φ₁ φ₂ => .and (φ₁.mapAP g) (φ₂.mapAP g)
    | .not φ => .not (φ.mapAP g)
    | .rel op e₁ e₂ => .rel op (e₁.mapAP g) (e₂.mapAP g)

  /-- Rename atomic propositions in `RatProbExpr` along `g : AP₁ → AP₂`. -/
  @[expose] def RatProbExpr.mapAP {AP₁ AP₂ : Type*} {n : ℕ} (g : AP₁ → AP₂) :
      RatProbExpr AP₁ n → RatProbExpr AP₂ n
    | .prob ψ => .prob (ψ.mapAP g)
    | .const q => .const q
    | .add e₁ e₂ => .add (e₁.mapAP g) (e₂.mapAP g)
    | .sub e₁ e₂ => .sub (e₁.mapAP g) (e₂.mapAP g)
    | .mul e₁ e₂ => .mul (e₁.mapAP g) (e₂.mapAP g)

  /-- Rename atomic propositions in `RatPathFormula` along `g : AP₁ → AP₂`. -/
  @[expose] def RatPathFormula.mapAP {AP₁ AP₂ : Type*} {n : ℕ} (g : AP₁ → AP₂) :
      RatPathFormula AP₁ n → RatPathFormula AP₂ n
    | .next φ => .next (φ.mapAP g)
    | .until φ₁ φ₂ => .until (φ₁.mapAP g) (φ₂.mapAP g)
end

theorem RatNQFormula.mapAP_imp {AP₁ AP₂ : Type*} {n : ℕ} (g : AP₁ → AP₂)
    (φ₁ φ₂ : RatNQFormula AP₁ n) :
    (RatNQFormula.imp φ₁ φ₂).mapAP g = .not (.and (φ₁.mapAP g) (.not (φ₂.mapAP g))) := rfl

theorem RatNQFormula.mapAP_probGlobally {AP₁ AP₂ : Type*} {n : ℕ} (g : AP₁ → AP₂)
    (φ : RatNQFormula AP₁ n) :
    (RatNQFormula.probGlobally φ).mapAP g =
      .sub (.const 1) (.prob (.until .tt (.not (φ.mapAP g)))) := rfl

@[simp]
theorem RatNQFormula.toNQ_tt {AP : Type*} {n : ℕ} :
    (RatNQFormula.tt : RatNQFormula AP n).toNQ = .tt := by
  rw [RatNQFormula.toNQ]

@[simp]
theorem RatNQFormula.toNQ_atom {AP : Type*} {n : ℕ} (a : AP) (i : Fin n) :
    (RatNQFormula.atom a i).toNQ = .atom a i := by
  rw [RatNQFormula.toNQ]

@[simp]
theorem RatNQFormula.toNQ_and {AP : Type*} {n : ℕ} (φ₁ φ₂ : RatNQFormula AP n) :
    (RatNQFormula.and φ₁ φ₂).toNQ = .and φ₁.toNQ φ₂.toNQ := by
  rw [RatNQFormula.toNQ]

@[simp]
theorem RatNQFormula.toNQ_not {AP : Type*} {n : ℕ} (φ : RatNQFormula AP n) :
    (RatNQFormula.not φ).toNQ = .not φ.toNQ := by
  rw [RatNQFormula.toNQ]

@[simp]
theorem RatNQFormula.toNQ_rel {AP : Type*} {n : ℕ} (op : RelOp) (e₁ e₂ : RatProbExpr AP n) :
    (RatNQFormula.rel op e₁ e₂).toNQ = .rel op e₁.toProbExpr e₂.toProbExpr := by
  rw [RatNQFormula.toNQ]

@[simp]
theorem RatProbExpr.toProbExpr_prob {AP : Type*} {n : ℕ} (ψ : RatPathFormula AP n) :
    (RatProbExpr.prob ψ).toProbExpr = .prob ψ.toPathFormula := by
  rw [RatProbExpr.toProbExpr]

@[simp]
theorem RatProbExpr.toProbExpr_const {AP : Type*} {n : ℕ} (q : ℚ) :
    (RatProbExpr.const q : RatProbExpr AP n).toProbExpr = .const (q : ℝ) := by
  rw [RatProbExpr.toProbExpr]

@[simp]
theorem RatProbExpr.toProbExpr_add {AP : Type*} {n : ℕ} (e₁ e₂ : RatProbExpr AP n) :
    (RatProbExpr.add e₁ e₂).toProbExpr = .add e₁.toProbExpr e₂.toProbExpr := by
  rw [RatProbExpr.toProbExpr]

@[simp]
theorem RatProbExpr.toProbExpr_sub {AP : Type*} {n : ℕ} (e₁ e₂ : RatProbExpr AP n) :
    (RatProbExpr.sub e₁ e₂).toProbExpr = .sub e₁.toProbExpr e₂.toProbExpr := by
  rw [RatProbExpr.toProbExpr]

@[simp]
theorem RatProbExpr.toProbExpr_mul {AP : Type*} {n : ℕ} (e₁ e₂ : RatProbExpr AP n) :
    (RatProbExpr.mul e₁ e₂).toProbExpr = .mul e₁.toProbExpr e₂.toProbExpr := by
  rw [RatProbExpr.toProbExpr]

@[simp]
theorem RatPathFormula.toPathFormula_next {AP : Type*} {n : ℕ} (φ : RatNQFormula AP n) :
    (RatPathFormula.next φ).toPathFormula = .next φ.toNQ := by
  rw [RatPathFormula.toPathFormula]

@[simp]
theorem RatPathFormula.toPathFormula_until {AP : Type*} {n : ℕ} (φ₁ φ₂ : RatNQFormula AP n) :
    (RatPathFormula.until φ₁ φ₂).toPathFormula = .until φ₁.toNQ φ₂.toNQ := by
  rw [RatPathFormula.toPathFormula]

@[simp]
theorem RatStutterFormula.toStutter_forallStut {AP : Type*} {nState nStut : ℕ}
    (v : Fin nState) (φ : RatStutterFormula AP nState (nStut + 1)) :
    (RatStutterFormula.forallStut v φ).toStutter = .forallStut v φ.toStutter := by
  rw [RatStutterFormula.toStutter]

@[simp]
theorem RatStutterFormula.toStutter_existsStut {AP : Type*} {nState nStut : ℕ}
    (v : Fin nState) (φ : RatStutterFormula AP nState (nStut + 1)) :
    (RatStutterFormula.existsStut v φ).toStutter = .existsStut v φ.toStutter := by
  rw [RatStutterFormula.toStutter]

@[simp]
theorem RatStutterFormula.toStutter_ofNQ {AP : Type*} {nState nStut : ℕ}
    (φ : RatNQFormula AP nStut) :
    (RatStutterFormula.ofNQ (nState := nState) φ).toStutter = .ofNQ φ.toNQ := by
  rw [RatStutterFormula.toStutter]

@[simp]
theorem RatStateFormula.toState_forallState {AP : Type*} {nSched nState : ℕ}
    (v : Fin nSched) (φ : RatStateFormula AP nSched (nState + 1)) :
    (RatStateFormula.forallState v φ).toState = .forallState v φ.toState := by
  rw [RatStateFormula.toState]

@[simp]
theorem RatStateFormula.toState_existsState {AP : Type*} {nSched nState : ℕ}
    (v : Fin nSched) (φ : RatStateFormula AP nSched (nState + 1)) :
    (RatStateFormula.existsState v φ).toState = .existsState v φ.toState := by
  rw [RatStateFormula.toState]

@[simp]
theorem RatStateFormula.toState_ofStut {AP : Type*} {nSched nState : ℕ}
    (φ : RatStutterFormula AP nState 0) :
    (RatStateFormula.ofStut (nSched := nSched) φ).toState = .ofStut φ.toStutter := by
  rw [RatStateFormula.toState]

@[simp]
theorem RatSchedFormula.toSched_forallSched {AP : Type*} {nSched : ℕ}
    (φ : RatSchedFormula AP (nSched + 1)) :
    (RatSchedFormula.forallSched φ).toSched = .forallSched φ.toSched := by
  rw [RatSchedFormula.toSched]

@[simp]
theorem RatSchedFormula.toSched_existsSched {AP : Type*} {nSched : ℕ}
    (φ : RatSchedFormula AP (nSched + 1)) :
    (RatSchedFormula.existsSched φ).toSched = .existsSched φ.toSched := by
  rw [RatSchedFormula.toSched]

@[simp]
theorem RatSchedFormula.toSched_ofState {AP : Type*} {nSched : ℕ}
    (φ : RatStateFormula AP nSched 0) :
    (RatSchedFormula.ofState φ).toSched = .ofState φ.toState := by
  rw [RatSchedFormula.toSched]

@[simp]
theorem RatHyperStateFormula.toHyperState_forallState {AP : Type*} {nSched nState : ℕ}
    (v : Fin nSched) (φ : RatHyperStateFormula AP nSched (nState + 1)) :
    (RatHyperStateFormula.forallState v φ).toHyperState = .forallState v φ.toHyperState := by
  rw [RatHyperStateFormula.toHyperState]

@[simp]
theorem RatHyperStateFormula.toHyperState_existsState {AP : Type*} {nSched nState : ℕ}
    (v : Fin nSched) (φ : RatHyperStateFormula AP nSched (nState + 1)) :
    (RatHyperStateFormula.existsState v φ).toHyperState = .existsState v φ.toHyperState := by
  rw [RatHyperStateFormula.toHyperState]

@[simp]
theorem RatHyperStateFormula.toHyperState_ofNQ {AP : Type*} {nSched nState : ℕ}
    (φ : RatNQFormula AP nState) :
    (RatHyperStateFormula.ofNQ (nSched := nSched) φ).toHyperState = .ofNQ φ.toNQ := by
  rw [RatHyperStateFormula.toHyperState]

@[simp]
theorem RatHyperSchedFormula.toHyperSched_forallSched {AP : Type*} {nSched : ℕ}
    (φ : RatHyperSchedFormula AP (nSched + 1)) :
    (RatHyperSchedFormula.forallSched φ).toHyperSched = .forallSched φ.toHyperSched := by
  rw [RatHyperSchedFormula.toHyperSched]

@[simp]
theorem RatHyperSchedFormula.toHyperSched_existsSched {AP : Type*} {nSched : ℕ}
    (φ : RatHyperSchedFormula AP (nSched + 1)) :
    (RatHyperSchedFormula.existsSched φ).toHyperSched = .existsSched φ.toHyperSched := by
  rw [RatHyperSchedFormula.toHyperSched]

@[simp]
theorem RatHyperSchedFormula.toHyperSched_ofState {AP : Type*} {nSched : ℕ}
    (φ : RatHyperStateFormula AP nSched 0) :
    (RatHyperSchedFormula.ofState φ).toHyperSched = .ofState φ.toHyperState := by
  rw [RatHyperSchedFormula.toHyperSched]

theorem RatNQFormula.toNQ_mapAP {AP₁ AP₂ : Type*} {n : ℕ} (g : AP₁ → AP₂)
    (φ : RatNQFormula AP₁ n) : (φ.mapAP g).toNQ = φ.toNQ.mapAP g := by
  exact @RatNQFormula.recOn AP₁ n
    (fun f => (f.mapAP g).toNQ = f.toNQ.mapAP g)
    (fun e => (e.mapAP g).toProbExpr = e.toProbExpr.mapAP g)
    (fun ψ => (ψ.mapAP g).toPathFormula = ψ.toPathFormula.mapAP g) φ
    (by simp [RatNQFormula.mapAP, NQFormula.mapAP])
    (fun _ _ => by simp [RatNQFormula.mapAP, NQFormula.mapAP])
    (fun _ _ ih₁ ih₂ => by simp [RatNQFormula.mapAP, NQFormula.mapAP, ih₁, ih₂])
    (fun _ ih => by simp [RatNQFormula.mapAP, NQFormula.mapAP, ih])
    (fun _ _ _ ih₁ ih₂ => by simp [RatNQFormula.mapAP, NQFormula.mapAP, ih₁, ih₂])
    (fun _ ih => by simp [RatProbExpr.mapAP, ProbExpr.mapAP, ih])
    (fun q => by
      simp only [RatProbExpr.mapAP, RatProbExpr.toProbExpr_const, ProbExpr.const, ProbExpr.mapAP]
      congr 1; funext i; exact Fin.elim0 i)
    (fun _ _ ih₁ ih₂ => by
      simp only [RatProbExpr.mapAP, RatProbExpr.toProbExpr_add, ProbExpr.add, ProbExpr.mapAP]
      congr 1; funext i; fin_cases i <;> assumption)
    (fun _ _ ih₁ ih₂ => by
      simp only [RatProbExpr.mapAP, RatProbExpr.toProbExpr_sub, ProbExpr.sub, ProbExpr.mapAP]
      congr 1; funext i; fin_cases i <;> assumption)
    (fun _ _ ih₁ ih₂ => by
      simp only [RatProbExpr.mapAP, RatProbExpr.toProbExpr_mul, ProbExpr.mul, ProbExpr.mapAP]
      congr 1; funext i; fin_cases i <;> assumption)
    (fun _ ih => by simp [RatPathFormula.mapAP, PathFormula.mapAP, ih])
    (fun _ _ ih₁ ih₂ => by simp [RatPathFormula.mapAP, PathFormula.mapAP, ih₁, ih₂])

end Papers.arxiv_2307_05282

end

end
