module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Maneth, Helmut Seidl, "Checking
   in Polynomial Time whether or not a Regular Tree Language is Deterministic Top-Down",
   arXiv:2306.00573, https://arxiv.org/abs/2306.00573. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00573.Characterization
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Basic.Finite.Defs

/-!
# Concrete Examples and Non-Vacuity Witnesses

Formalization of the concrete examples in Sebastian Maneth and Helmut Seidl,
*"Checking in Polynomial Time whether or not a Regular Tree Language is Deterministic Top-Down"*
(`arXiv:2306.00573`):

* **Introduction non-DTA example (`main.tex:232-233`)**: the two-tree language
  `L = {f(a, b), f(b, a)}` is recognized by a reduced 3-state DBA whose completion has a conflict,
  so `L` is not deterministic top-down (witnessing Lemma 1 and the negative side of Theorem 1).
* **Christof Löding's counterexample to Leupold–Maneth and Example 1 (`main.tex:281-317`,
  `main.tex:586-646`)**: the 7-state DBA `exDBA` recognizing
  `{f(x, y) | x, y ∈ {a, b}} ∪ {g^n(f(a, b)) | n > 0 odd} ∪ {g^n(f(b, a)) | n > 0 even}`.
  We verify that `exDBA` is reduced, characterize `exDBA.language`, compute the reachable
  transitions of its associated DTA matching Example 1, prove that `exDBA.complete` has no
  conflicts, deduce that `L(exDBA)` is deterministic top-down (witnessing Lemma 2, Lemma 3, and
  the positive side of Theorem 1), and verify that `exDBA` violates the transition-closure
  property of Leupold–Maneth (FCT 2021).
-/

public section

namespace Papers.arxiv_2306_00573

/-! ### Introduction example: `{f(a, b), f(b, a)}` is not deterministic top-down -/

/-- Symbols of the ranked alphabet `{f^(2), a^(0), b^(0)}`. -/
inductive PairSym : Type
  /-- Binary symbol `f`. -/
  | f
  /-- Nullary symbol `a`. -/
  | a
  /-- Nullary symbol `b`. -/
  | b
  deriving DecidableEq

/-- The ranked alphabet `{f^(2), a^(0), b^(0)}` (`main.tex:232-233`, `382`). -/
abbrev pairAlphabet : RankedAlphabet.{0} where
  Sym := PairSym
  arity
    | .f => 2
    | .a => 0
    | .b => 0

/-- Leaf tree `a` over `pairAlphabet`. -/
def pairTreeA : Tree pairAlphabet := .node .a Fin.elim0

/-- Leaf tree `b` over `pairAlphabet`. -/
def pairTreeB : Tree pairAlphabet := .node .b Fin.elim0

/-- Binary tree `f(t₁, t₂)` over `pairAlphabet`. -/
def pairTreeF (t₁ t₂ : Tree pairAlphabet) : Tree pairAlphabet :=
  .node .f ![t₁, t₂]

/-- States of the 3-state DBA recognizing `{f(a, b), f(b, a)}`. -/
inductive PairState : Type
  /-- State reached on `a`. -/
  | qa
  /-- State reached on `b`. -/
  | qb
  /-- Accepting state reached on `f(a, b)` and `f(b, a)`. -/
  | qf
  deriving DecidableEq

instance : Finite PairState :=
  Finite.intro (n := 3)
    { toFun := fun s => match s with | .qa => 0 | .qb => 1 | .qf => 2
      invFun := fun i => match i with | ⟨0, _⟩ => .qa | ⟨1, _⟩ => .qb | ⟨2, _⟩ => .qf
      left_inv := fun s => by cases s <;> rfl
      right_inv := by decide }

/-- The reduced 3-state DBA recognizing `{f(a, b), f(b, a)}`. -/
def pairDBA : DBA pairAlphabet PairState where
  delta
    | .a, _ => some .qa
    | .b, _ => some .qb
    | .f, w =>
        match w 0, w 1 with
        | .qa, .qb => some .qf
        | .qb, .qa => some .qf
        | _, _ => none
  final := {.qf}

/-- `pairDBA` evaluates `a` to `qa`. -/
@[simp]
theorem pairDBA_eval_a : pairDBA.eval pairTreeA = some .qa := by
  rw [pairTreeA, DBA.eval_node_eq_some_iff]
  exact ⟨Fin.elim0, fun i => Fin.elim0 i, rfl⟩

/-- `pairDBA` evaluates `b` to `qb`. -/
@[simp]
theorem pairDBA_eval_b : pairDBA.eval pairTreeB = some .qb := by
  rw [pairTreeB, DBA.eval_node_eq_some_iff]
  exact ⟨Fin.elim0, fun i => Fin.elim0 i, rfl⟩

/-- `pairDBA` is reduced: all three states `qa`, `qb`, `qf` are reachable. -/
theorem pairDBA_isReduced : pairDBA.IsReduced := by
  rw [DBA.isReduced_iff]
  intro q
  rw [DBA.reachable_iff]
  cases q with
  | qa => exact ⟨pairTreeA, pairDBA_eval_a⟩
  | qb => exact ⟨pairTreeB, pairDBA_eval_b⟩
  | qf =>
    refine ⟨pairTreeF pairTreeA pairTreeB, ?_⟩
    rw [pairTreeF, DBA.eval_node_eq_some_iff]
    refine ⟨![.qa, .qb], fun i =>
      Fin.cases pairDBA_eval_a (fun j => Fin.cases pairDBA_eval_b (fun k => Fin.elim0 k) j) i, rfl⟩

/-- `pairDBA` recognizes exactly the two-tree language `{f(a, b), f(b, a)}`. -/
theorem pairDBA_language_eq :
    pairDBA.language = {pairTreeF pairTreeA pairTreeB, pairTreeF pairTreeB pairTreeA} := by
  ext t
  rw [DBA.mem_language_iff]
  constructor
  · rintro ⟨q, hq, hev⟩
    have hq' : q = .qf := hq
    subst hq'
    cases t with
    | node sym cs =>
      cases sym with
      | a =>
        rw [DBA.eval_node_eq_some_iff] at hev
        obtain ⟨_, _, hδ⟩ := hev
        cases hδ
      | b =>
        rw [DBA.eval_node_eq_some_iff] at hev
        obtain ⟨_, _, hδ⟩ := hev
        cases hδ
      | f =>
        rw [DBA.eval_node_eq_some_iff] at hev
        obtain ⟨qs, hcs, hδ⟩ := hev
        have hleaf : ∀ (u : Tree pairAlphabet),
            (pairDBA.eval u = some .qa → u = pairTreeA) ∧
            (pairDBA.eval u = some .qb → u = pairTreeB) := by
          intro u
          cases u with
          | node s ds =>
            cases s with
            | a =>
              constructor
              · intro _
                rw [pairTreeA]; congr 1; funext i; exact Fin.elim0 i
              · intro h
                rw [DBA.eval_node_eq_some_iff] at h
                obtain ⟨_, _, h'⟩ := h; cases h'
            | b =>
              constructor
              · intro h
                rw [DBA.eval_node_eq_some_iff] at h
                obtain ⟨_, _, h'⟩ := h; cases h'
              · intro _
                rw [pairTreeB]; congr 1; funext i; exact Fin.elim0 i
            | f =>
              constructor <;> (
                intro h
                rw [DBA.eval_node_eq_some_iff] at h
                obtain ⟨ws, _, h'⟩ := h
                simp only [pairDBA] at h'
                cases h0 : ws 0 <;> cases h1 : ws 1 <;> simp [h0, h1] at h')
        simp only [pairDBA] at hδ
        cases h0 : qs 0 <;> cases h1 : qs 1 <;> simp [h0, h1] at hδ
        · left
          have hc0 : cs 0 = pairTreeA := (hleaf (cs 0)).1 (h0 ▸ hcs 0)
          have hc1 : cs 1 = pairTreeB := (hleaf (cs 1)).2 (h1 ▸ hcs 1)
          simp only [pairTreeF, Tree.node.injEq, heq_eq_eq, true_and]
          funext i
          refine Fin.cases hc0 (fun j => Fin.cases hc1 (fun k => Fin.elim0 k) j) i
        · right
          have hc0 : cs 0 = pairTreeB := (hleaf (cs 0)).2 (h0 ▸ hcs 0)
          have hc1 : cs 1 = pairTreeA := (hleaf (cs 1)).1 (h1 ▸ hcs 1)
          rw [Set.mem_singleton_iff]
          simp only [pairTreeF, Tree.node.injEq, heq_eq_eq, true_and]
          funext i
          refine Fin.cases hc0 (fun j => Fin.cases hc1 (fun k => Fin.elim0 k) j) i
  · rintro (rfl | rfl)
    · refine ⟨.qf, rfl, ?_⟩
      rw [pairTreeF, DBA.eval_node_eq_some_iff]
      exact ⟨![.qa, .qb], fun i =>
        Fin.cases pairDBA_eval_a (fun j => Fin.cases pairDBA_eval_b (fun k => Fin.elim0 k) j) i,
        rfl⟩
    · refine ⟨.qf, rfl, ?_⟩
      rw [pairTreeF, DBA.eval_node_eq_some_iff]
      exact ⟨![.qb, .qa], fun i =>
        Fin.cases pairDBA_eval_b (fun j => Fin.cases pairDBA_eval_a (fun k => Fin.elim0 k) j) i,
        rfl⟩

/-- `pairDBA.complete` has the conflict `(some qf, some qf, none)`. -/
theorem pairDBA_complete_hasConflict : pairDBA.complete.HasConflict := by
  rw [DBA.hasConflict_iff]
  refine ⟨some .qf, some .qf, none, (DBA.isConflict_iff _ _ _ _).mpr ?_⟩
  refine ⟨.f, le_rfl, .hole,
    ![some .qa, some .qb], ![some .qb, some .qa], 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [DBA.complete_delta]
    have hseq : optionSeq ![some PairState.qa, some .qb] = some ![.qa, .qb] := by
      rw [optionSeq_eq_some_iff]
      intro i; exact Fin.cases rfl (fun l => Fin.cases rfl (fun k => Fin.elim0 k) l) i
    rw [hseq, Option.bind_some]; rfl
  · rw [DBA.complete_delta]
    have hseq : optionSeq ![some PairState.qb, some .qa] = some ![.qb, .qa] := by
      rw [optionSeq_eq_some_iff]
      intro i; exact Fin.cases rfl (fun l => Fin.cases rfl (fun k => Fin.elim0 k) l) i
    rw [hseq, Option.bind_some]; rfl
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    have hupd : Function.update (![some PairState.qa, some .qb]) 1 (some .qa) =
        ![some .qa, some .qa] := by
      funext i
      refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i
    rw [hupd, DBA.complete_delta]
    have hseq : optionSeq ![some PairState.qa, some .qa] = some ![.qa, .qa] := by
      rw [optionSeq_eq_some_iff]
      intro i; exact Fin.cases rfl (fun l => Fin.cases rfl (fun k => Fin.elim0 k) l) i
    rw [hseq, Option.bind_some]; rfl
  · exact ⟨some .qf, by rw [DBA.complete_final]; exact ⟨.qf, rfl, rfl⟩, DBA.evalContext_hole _ _⟩
  · exact ⟨some .qf, by rw [DBA.complete_final]; exact ⟨.qf, rfl, rfl⟩, DBA.evalContext_hole _ _⟩
  · intro r hr h
    rw [DBA.complete_final] at hr
    rw [DBA.evalContext_hole] at h
    rcases hr with ⟨q, _, rfl⟩
    cases h

/-- The language `{f(a, b), f(b, a)}` is not deterministic top-down (`main.tex:232-233`),
simultaneously serving as a joint non-vacuity witness for Lemma 1. -/
theorem pairDBA_not_isDeterministicTopDown : ¬ IsDeterministicTopDown pairDBA.language := by
  rw [← pairDBA.complete_language]
  exact DBA.not_isDeterministicTopDown_complete_of_hasConflict pairDBA_isReduced
    pairDBA_complete_hasConflict

/-! ### Example 1 (`main.tex:586-646`) and Löding's counterexample (`main.tex:281-317`) -/

/-- Symbols of the ranked alphabet `{f^(2), g^(1), a^(0), b^(0)}`. -/
inductive ExSym : Type
  /-- Binary symbol `f`. -/
  | f
  /-- Unary symbol `g`. -/
  | g
  /-- Nullary symbol `a`. -/
  | a
  /-- Nullary symbol `b`. -/
  | b
  deriving DecidableEq

/-- The ranked alphabet `{f^(2), g^(1), a^(0), b^(0)}` of Example 1 (`main.tex:586-646`). -/
abbrev exAlphabet : RankedAlphabet.{0} where
  Sym := ExSym
  arity
    | .f => 2
    | .g => 1
    | .a => 0
    | .b => 0

/-- Leaf tree `a` over `exAlphabet`. -/
def exTreeA : Tree exAlphabet := .node .a Fin.elim0

/-- Leaf tree `b` over `exAlphabet`. -/
def exTreeB : Tree exAlphabet := .node .b Fin.elim0

/-- Binary tree `f(t₁, t₂)` over `exAlphabet`. -/
def exTreeF (t₁ t₂ : Tree exAlphabet) : Tree exAlphabet := .node .f ![t₁, t₂]

/-- Unary chain `g^n(t)` over `exAlphabet`. -/
def exTreeG : ℕ → Tree exAlphabet → Tree exAlphabet
  | 0, t => t
  | n + 1, t => .node .g ![exTreeG n t]

/-- The seven states `{q, q_a, q_b, p, p', p_{ab}, p_{ba}}` of Example 1 (`main.tex:587`). -/
inductive ExState : Type
  /-- Final state `q` reached on `f(a, a)` and `f(b, b)`. -/
  | q
  /-- State `q_a` reached on `a`. -/
  | qa
  /-- State `q_b` reached on `b`. -/
  | qb
  /-- Final state `p` reached on odd `g`-chains above `f(a, b)` or even positive `g`-chains
  above `f(b, a)`. -/
  | p
  /-- Non-final state `p'` alternating with `p` under `g`. -/
  | p'
  /-- Final state `p_{ab}` reached on `f(a, b)`. -/
  | pab
  /-- Final state `p_{ba}` reached on `f(b, a)`. -/
  | pba
  deriving DecidableEq

instance : Finite ExState :=
  Finite.intro (n := 7)
    { toFun := fun s =>
        match s with
        | .q => 0 | .qa => 1 | .qb => 2 | .p => 3 | .p' => 4 | .pab => 5 | .pba => 6
      invFun := fun i =>
        match i with
        | ⟨0, _⟩ => .q | ⟨1, _⟩ => .qa | ⟨2, _⟩ => .qb | ⟨3, _⟩ => .p
        | ⟨4, _⟩ => .p' | ⟨5, _⟩ => .pab | ⟨6, _⟩ => .pba
      left_inv := fun s => by cases s <;> rfl
      right_inv := by decide }

/-- The 7-state DBA of Example 1 (`main.tex:587-599`). -/
def exDBA : DBA exAlphabet ExState where
  delta
    | .a, _ => some .qa
    | .b, _ => some .qb
    | .f, w =>
        match w 0, w 1 with
        | .qa, .qa => some .q
        | .qb, .qb => some .q
        | .qa, .qb => some .pab
        | .qb, .qa => some .pba
        | _, _ => none
    | .g, w =>
        match w 0 with
        | .pab => some .p
        | .pba => some .p'
        | .p' => some .p
        | .p => some .p'
        | _ => none
  final := {.q, .p, .pab, .pba}

/-- `exDBA` evaluates `a` to `qa`. -/
@[simp]
theorem exDBA_eval_a : exDBA.eval exTreeA = some .qa := by
  rw [exTreeA, DBA.eval_node_eq_some_iff]
  exact ⟨Fin.elim0, fun i => Fin.elim0 i, rfl⟩

/-- `exDBA` evaluates `b` to `qb`. -/
@[simp]
theorem exDBA_eval_b : exDBA.eval exTreeB = some .qb := by
  rw [exTreeB, DBA.eval_node_eq_some_iff]
  exact ⟨Fin.elim0, fun i => Fin.elim0 i, rfl⟩

/-- Helper: `exDBA.eval` on `exTreeF t₁ t₂`. -/
private theorem exDBA_eval_f (t₁ t₂ : Tree exAlphabet) (s₁ s₂ : ExState)
    (h₁ : exDBA.eval t₁ = some s₁) (h₂ : exDBA.eval t₂ = some s₂) :
    exDBA.eval (exTreeF t₁ t₂) = exDBA.delta .f ![s₁, s₂] := by
  rw [exTreeF, DBA.eval_node]
  have hseq : optionSeq (fun i : Fin 2 => exDBA.eval (![t₁, t₂] i)) = some ![s₁, s₂] := by
    rw [optionSeq_eq_some_iff]
    intro i
    exact Fin.cases h₁ (fun j => Fin.cases h₂ (fun k => Fin.elim0 k) j) i
  rw [hseq, Option.bind_some]

/-- Helper: `exDBA.eval` on `.node .g ![t]`. -/
private theorem exDBA_eval_g_one (t : Tree exAlphabet) (s : ExState)
    (h : exDBA.eval t = some s) :
    exDBA.eval (.node .g ![t]) = exDBA.delta .g ![s] := by
  rw [DBA.eval_node]
  have hseq : optionSeq (fun i : Fin 1 => exDBA.eval (![t] i)) = some ![s] := by
    rw [optionSeq_eq_some_iff]
    intro i
    exact Fin.cases h (fun k => Fin.elim0 k) i
  rw [hseq, Option.bind_some]

/-- `exDBA` is reduced: all 7 states are reachable (`main.tex:587-599`). -/
theorem exDBA_isReduced : exDBA.IsReduced := by
  rw [DBA.isReduced_iff]
  intro s
  rw [DBA.reachable_iff]
  cases s with
  | qa => exact ⟨exTreeA, exDBA_eval_a⟩
  | qb => exact ⟨exTreeB, exDBA_eval_b⟩
  | q =>
    exact ⟨exTreeF exTreeA exTreeA, exDBA_eval_f exTreeA exTreeA .qa .qa exDBA_eval_a exDBA_eval_a⟩
  | pab =>
    exact ⟨exTreeF exTreeA exTreeB, exDBA_eval_f exTreeA exTreeB .qa .qb exDBA_eval_a exDBA_eval_b⟩
  | pba =>
    exact ⟨exTreeF exTreeB exTreeA, exDBA_eval_f exTreeB exTreeA .qb .qa exDBA_eval_b exDBA_eval_a⟩
  | p =>
    refine ⟨exTreeG 1 (exTreeF exTreeA exTreeB), ?_⟩
    exact exDBA_eval_g_one _ .pab (exDBA_eval_f exTreeA exTreeB .qa .qb exDBA_eval_a exDBA_eval_b)
  | p' =>
    refine ⟨exTreeG 1 (exTreeF exTreeB exTreeA), ?_⟩
    exact exDBA_eval_g_one _ .pba (exDBA_eval_f exTreeB exTreeA .qb .qa exDBA_eval_b exDBA_eval_a)

/-- Exact state classification for `exDBA.eval`: every tree reaching a state of `exDBA` has the
form described in Christof Löding's example (`main.tex:284-294`). -/
private theorem exDBA_eval_classify (t : Tree exAlphabet) :
    (exDBA.eval t = some .qa ↔ t = exTreeA) ∧
    (exDBA.eval t = some .qb ↔ t = exTreeB) ∧
    (exDBA.eval t = some .q ↔
      t = exTreeF exTreeA exTreeA ∨ t = exTreeF exTreeB exTreeB) ∧
    (exDBA.eval t = some .pab ↔ t = exTreeF exTreeA exTreeB) ∧
    (exDBA.eval t = some .pba ↔ t = exTreeF exTreeB exTreeA) ∧
    (exDBA.eval t = some .p ↔
      (∃ n, Odd n ∧ t = exTreeG n (exTreeF exTreeA exTreeB)) ∨
      (∃ n, 0 < n ∧ Even n ∧ t = exTreeG n (exTreeF exTreeB exTreeA))) ∧
    (exDBA.eval t = some .p' ↔
      (∃ n, 0 < n ∧ Even n ∧ t = exTreeG n (exTreeF exTreeA exTreeB)) ∨
      (∃ n, Odd n ∧ t = exTreeG n (exTreeF exTreeB exTreeA))) := by
  induction t with
  | node sym cs ih =>
    cases sym with
    | a =>
      have htree : Tree.node ExSym.a cs = exTreeA := by
        rw [exTreeA]; congr 1; funext i; exact Fin.elim0 i
      rw [htree, exDBA_eval_a]
      refine ⟨by simp, by simp [exTreeA, exTreeB], by simp [exTreeA, exTreeF],
        by simp [exTreeA, exTreeF], by simp [exTreeA, exTreeF], ?_, ?_⟩
      · constructor
        · intro h; cases h
        · rintro (⟨n, hn, heq⟩ | ⟨n, hn, _, heq⟩)
          · cases n with
            | zero => simp at hn
            | succ m => cases heq
          · cases n with
            | zero => omega
            | succ m => cases heq
      · constructor
        · intro h; cases h
        · rintro (⟨n, hn, _, heq⟩ | ⟨n, hn, heq⟩)
          · cases n with
            | zero => omega
            | succ m => cases heq
          · cases n with
            | zero => simp at hn
            | succ m => cases heq
    | b =>
      have htree : Tree.node ExSym.b cs = exTreeB := by
        rw [exTreeB]; congr 1; funext i; exact Fin.elim0 i
      rw [htree, exDBA_eval_b]
      refine ⟨by simp [exTreeA, exTreeB], by simp, by simp [exTreeB, exTreeF],
        by simp [exTreeB, exTreeF], by simp [exTreeB, exTreeF], ?_, ?_⟩
      · constructor
        · intro h; cases h
        · rintro (⟨n, hn, heq⟩ | ⟨n, hn, _, heq⟩)
          · cases n with
            | zero => simp at hn
            | succ m => cases heq
          · cases n with
            | zero => omega
            | succ m => cases heq
      · constructor
        · intro h; cases h
        · rintro (⟨n, hn, _, heq⟩ | ⟨n, hn, heq⟩)
          · cases n with
            | zero => omega
            | succ m => cases heq
          · cases n with
            | zero => simp at hn
            | succ m => cases heq
    | f =>
      have htree : Tree.node ExSym.f cs = exTreeF (cs 0) (cs 1) := by
        rw [exTreeF]; congr 1; funext i
        exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i
      have hneqG : ∀ (n : ℕ) (u : Tree exAlphabet), 0 < n →
          Tree.node ExSym.f cs ≠ exTreeG n u := by
        intro n u hn heq
        cases n with
        | zero => omega
        | succ m => cases heq
      have hfeq : ∀ (t₁ t₂ : Tree exAlphabet),
          Tree.node ExSym.f cs = exTreeF t₁ t₂ ↔ cs 0 = t₁ ∧ cs 1 = t₂ := by
        intro t₁ t₂
        rw [htree, exTreeF]
        constructor
        · intro h
          have hfun := eq_of_heq (Tree.node.inj h).2
          exact ⟨congrFun hfun 0, congrFun hfun 1⟩
        · rintro ⟨h0, h1⟩
          congr 1; funext i
          exact Fin.cases h0 (fun j => Fin.cases h1 (fun k => Fin.elim0 k) j) i
      have h0 := ih 0
      have h1 := ih 1
      have hno : ∀ s : ExState,
          s = .qa ∨ s = .qb ∨ s = .p ∨ s = .p' → exDBA.eval (.node .f cs) ≠ some s := by
        intro s hs h
        rw [DBA.eval_node_eq_some_iff] at h
        obtain ⟨qs, _, hδ⟩ := h
        dsimp only [exDBA] at hδ
        cases hq0 : qs 0 <;> cases hq1 : qs 1 <;> rw [hq0, hq1] at hδ <;> cases hδ <;>
          rcases hs with h' | h' | h' | h' <;> cases h'
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact ⟨fun h => False.elim (hno .qa (Or.inl rfl) h), fun h => by cases h⟩
      · exact ⟨fun h => False.elim (hno .qb (Or.inr (Or.inl rfl)) h), fun h => by cases h⟩
      · constructor
        · intro h
          rw [DBA.eval_node_eq_some_iff] at h
          obtain ⟨qs, hqs, hδ⟩ := h
          simp only [exDBA] at hδ
          cases hq0 : qs 0 <;> cases hq1 : qs 1 <;> simp [hq0, hq1] at hδ
          · left; exact (hfeq _ _).mpr ⟨h0.1.mp (hq0 ▸ hqs 0), h1.1.mp (hq1 ▸ hqs 1)⟩
          · right; exact (hfeq _ _).mpr ⟨h0.2.1.mp (hq0 ▸ hqs 0), h1.2.1.mp (hq1 ▸ hqs 1)⟩
        · rintro (h | h)
          · obtain ⟨hc0, hc1⟩ := (hfeq _ _).mp h
            rw [htree, hc0, hc1]
            exact exDBA_eval_f exTreeA exTreeA .qa .qa exDBA_eval_a exDBA_eval_a
          · obtain ⟨hc0, hc1⟩ := (hfeq _ _).mp h
            rw [htree, hc0, hc1]
            exact exDBA_eval_f exTreeB exTreeB .qb .qb exDBA_eval_b exDBA_eval_b
      · constructor
        · intro h
          rw [DBA.eval_node_eq_some_iff] at h
          obtain ⟨qs, hqs, hδ⟩ := h
          simp only [exDBA] at hδ
          cases hq0 : qs 0 <;> cases hq1 : qs 1 <;> simp [hq0, hq1] at hδ
          exact (hfeq _ _).mpr ⟨h0.1.mp (hq0 ▸ hqs 0), h1.2.1.mp (hq1 ▸ hqs 1)⟩
        · intro h
          obtain ⟨hc0, hc1⟩ := (hfeq _ _).mp h
          rw [htree, hc0, hc1]
          exact exDBA_eval_f exTreeA exTreeB .qa .qb exDBA_eval_a exDBA_eval_b
      · constructor
        · intro h
          rw [DBA.eval_node_eq_some_iff] at h
          obtain ⟨qs, hqs, hδ⟩ := h
          simp only [exDBA] at hδ
          cases hq0 : qs 0 <;> cases hq1 : qs 1 <;> simp [hq0, hq1] at hδ
          exact (hfeq _ _).mpr ⟨h0.2.1.mp (hq0 ▸ hqs 0), h1.1.mp (hq1 ▸ hqs 1)⟩
        · intro h
          obtain ⟨hc0, hc1⟩ := (hfeq _ _).mp h
          rw [htree, hc0, hc1]
          exact exDBA_eval_f exTreeB exTreeA .qb .qa exDBA_eval_b exDBA_eval_a
      · constructor
        · intro h; exact False.elim (hno .p (Or.inr (Or.inr (Or.inl rfl))) h)
        · rintro (⟨n, hn, heq⟩ | ⟨n, hn, _, heq⟩)
          · exact False.elim (hneqG n _ (Nat.pos_of_ne_zero (by rintro rfl; simp at hn)) heq)
          · exact False.elim (hneqG n _ hn heq)
      · constructor
        · intro h; exact False.elim (hno .p' (Or.inr (Or.inr (Or.inr rfl))) h)
        · rintro (⟨n, hn, _, heq⟩ | ⟨n, hn, heq⟩)
          · exact False.elim (hneqG n _ hn heq)
          · exact False.elim (hneqG n _ (Nat.pos_of_ne_zero (by rintro rfl; simp at hn)) heq)
    | g =>
      have htree : Tree.node (R := exAlphabet) ExSym.g cs =
          Tree.node (R := exAlphabet) ExSym.g ![cs 0] := by
        congr 1; funext i; exact Fin.cases rfl (fun k => Fin.elim0 k) i
      have hgeq : ∀ (n : ℕ) (u : Tree exAlphabet),
          Tree.node ExSym.g cs = exTreeG (n + 1) u ↔ cs 0 = exTreeG n u := by
        intro n u
        rw [htree, exTreeG]
        constructor
        · intro h
          have hfun := eq_of_heq (Tree.node.inj h).2
          exact congrFun hfun 0
        · intro h
          congr 1; funext i; exact Fin.cases h (fun k => Fin.elim0 k) i
      have h0 := ih 0
      have hno : ∀ s : ExState,
          s = .qa ∨ s = .qb ∨ s = .q ∨ s = .pab ∨ s = .pba →
          exDBA.eval (.node .g cs) ≠ some s := by
        intro s hs h
        rw [DBA.eval_node_eq_some_iff] at h
        obtain ⟨qs, _, hδ⟩ := h
        dsimp only [exDBA] at hδ
        cases hq0 : qs 0 <;> rw [hq0] at hδ <;> cases hδ <;>
          rcases hs with h' | h' | h' | h' | h' <;> cases h'
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact ⟨fun h => False.elim (hno .qa (Or.inl rfl) h), fun h => by cases h⟩
      · exact ⟨fun h => False.elim (hno .qb (Or.inr (Or.inl rfl)) h), fun h => by cases h⟩
      · exact ⟨fun h => False.elim (hno .q (Or.inr (Or.inr (Or.inl rfl))) h),
          fun h => by rcases h with h | h <;> cases h⟩
      · exact ⟨fun h => False.elim (hno .pab (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) h),
          fun h => by cases h⟩
      · exact ⟨fun h => False.elim (hno .pba (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) h),
          fun h => by cases h⟩
      · constructor
        · intro h
          rw [DBA.eval_node_eq_some_iff] at h
          obtain ⟨qs, hqs, hδ⟩ := h
          simp only [exDBA] at hδ
          cases hq0 : qs 0 <;> simp [hq0] at hδ
          · rcases h0.2.2.2.2.2.2.mp (hq0 ▸ hqs 0) with ⟨n, _, heven, hc⟩ | ⟨n, hodd, hc⟩
            · left
              exact ⟨n + 1, heven.add_one, (hgeq n _).mpr hc⟩
            · right
              exact ⟨n + 1, Nat.succ_pos n, hodd.add_one, (hgeq n _).mpr hc⟩
          · left
            exact ⟨1, odd_one, (hgeq 0 _).mpr (h0.2.2.2.1.mp (hq0 ▸ hqs 0))⟩
        · rintro (⟨n, hodd, heq⟩ | ⟨n, hn, heven, heq⟩)
          · cases n with
            | zero => simp at hodd
            | succ m =>
              have hc := (hgeq m _).mp heq
              rw [htree]
              cases m with
              | zero =>
                exact exDBA_eval_g_one _ .pab (h0.2.2.2.1.mpr hc)
              | succ m' =>
                have hev : Even (m' + 1) := by
                  obtain ⟨k, hk⟩ := hodd
                  exact ⟨k, by omega⟩
                exact exDBA_eval_g_one _ .p'
                  (h0.2.2.2.2.2.2.mpr (Or.inl ⟨m' + 1, Nat.succ_pos m', hev, hc⟩))
          · cases n with
            | zero => omega
            | succ m =>
              have hc := (hgeq m _).mp heq
              have hodd : Odd m := Nat.odd_iff.mpr (by
                have := Nat.even_iff.mp heven; omega)
              rw [htree]
              exact exDBA_eval_g_one _ .p' (h0.2.2.2.2.2.2.mpr (Or.inr ⟨m, hodd, hc⟩))
      · constructor
        · intro h
          rw [DBA.eval_node_eq_some_iff] at h
          obtain ⟨qs, hqs, hδ⟩ := h
          simp only [exDBA] at hδ
          cases hq0 : qs 0 <;> simp [hq0] at hδ
          · rcases h0.2.2.2.2.2.1.mp (hq0 ▸ hqs 0) with ⟨n, hodd, hc⟩ | ⟨n, _, heven, hc⟩
            · left
              exact ⟨n + 1, Nat.succ_pos n, hodd.add_one, (hgeq n _).mpr hc⟩
            · right
              exact ⟨n + 1, heven.add_one, (hgeq n _).mpr hc⟩
          · right
            exact ⟨1, odd_one, (hgeq 0 _).mpr (h0.2.2.2.2.1.mp (hq0 ▸ hqs 0))⟩
        · rintro (⟨n, hn, heven, heq⟩ | ⟨n, hodd, heq⟩)
          · cases n with
            | zero => omega
            | succ m =>
              have hc := (hgeq m _).mp heq
              have hodd : Odd m := Nat.odd_iff.mpr (by
                have := Nat.even_iff.mp heven; omega)
              rw [htree]
              exact exDBA_eval_g_one _ .p (h0.2.2.2.2.2.1.mpr (Or.inl ⟨m, hodd, hc⟩))
          · cases n with
            | zero => simp at hodd
            | succ m =>
              have hc := (hgeq m _).mp heq
              rw [htree]
              cases m with
              | zero =>
                exact exDBA_eval_g_one _ .pba (h0.2.2.2.2.1.mpr hc)
              | succ m' =>
                have hev : Even (m' + 1) := by
                  obtain ⟨k, hk⟩ := hodd
                  exact ⟨k, by omega⟩
                exact exDBA_eval_g_one _ .p
                  (h0.2.2.2.2.2.1.mpr (Or.inr ⟨m' + 1, Nat.succ_pos m', hev, hc⟩))

/-- `exDBA` recognizes exactly Christof Löding's language (`main.tex:284-294`). -/
theorem exDBA_language_eq :
    exDBA.language =
      {t | (∃ x y : Bool, t = exTreeF (if x then exTreeA else exTreeB)
              (if y then exTreeA else exTreeB)) ∨
           (∃ n : ℕ, 0 < n ∧ Odd n ∧ t = exTreeG n (exTreeF exTreeA exTreeB)) ∨
           (∃ n : ℕ, 0 < n ∧ Even n ∧ t = exTreeG n (exTreeF exTreeB exTreeA))} := by
  ext t
  rw [DBA.mem_language_iff, Set.mem_ofPred_eq]
  have hcls := exDBA_eval_classify t
  constructor
  · rintro ⟨s, hs, hev⟩
    simp only [exDBA, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · rcases hcls.2.2.1.mp hev with rfl | rfl
      · exact Or.inl ⟨true, true, rfl⟩
      · exact Or.inl ⟨false, false, rfl⟩
    · rcases hcls.2.2.2.2.2.1.mp hev with ⟨n, hodd, rfl⟩ | ⟨n, hn, hev', rfl⟩
      · exact Or.inr (Or.inl ⟨n, Nat.pos_of_ne_zero (by rintro rfl; simp at hodd), hodd, rfl⟩)
      · exact Or.inr (Or.inr ⟨n, hn, hev', rfl⟩)
    · exact Or.inl ⟨true, false, hcls.2.2.2.1.mp hev⟩
    · exact Or.inl ⟨false, true, hcls.2.2.2.2.1.mp hev⟩
  · rintro (⟨x, y, rfl⟩ | ⟨n, _, hodd, rfl⟩ | ⟨n, hn, hev', rfl⟩)
    · cases x <;> cases y
      · exact ⟨.q, by simp [exDBA], hcls.2.2.1.mpr (Or.inr rfl)⟩
      · exact ⟨.pba, by simp [exDBA], hcls.2.2.2.2.1.mpr rfl⟩
      · exact ⟨.pab, by simp [exDBA], hcls.2.2.2.1.mpr rfl⟩
      · exact ⟨.q, by simp [exDBA], hcls.2.2.1.mpr (Or.inl rfl)⟩
    · exact ⟨.p, by simp [exDBA], hcls.2.2.2.2.2.1.mpr (Or.inl ⟨n, hodd, rfl⟩)⟩
    · exact ⟨.p, by simp [exDBA], hcls.2.2.2.2.2.1.mpr (Or.inr ⟨n, hn, hev', rfl⟩)⟩

/-- On every non-hole context, `exDBA` rejects `q`, and sends `pab` and `pba` to opposite states
among `{p, p'}` (or rejects both), so `pab` and `pba` are never simultaneously accepted by a
non-hole context. -/
private theorem exDBA_evalContext_nonhole (c : Context exAlphabet) (hc : c ≠ .hole) :
    (∀ r ∈ exDBA.final, exDBA.evalContext .q c ≠ some r) ∧
    ¬ ((∃ r ∈ exDBA.final, exDBA.evalContext .pab c = some r) ∧
       (∃ r' ∈ exDBA.final, exDBA.evalContext .pba c = some r')) := by
  have hpair : ∀ (d : Context exAlphabet),
      (exDBA.evalContext .p d = some .p ∧ exDBA.evalContext .p' d = some .p') ∨
      (exDBA.evalContext .p d = some .p' ∧ exDBA.evalContext .p' d = some .p) ∨
      (exDBA.evalContext .p d = none ∧ exDBA.evalContext .p' d = none) := by
    intro d
    induction d with
    | hole => exact Or.inl ⟨DBA.evalContext_hole _ _, DBA.evalContext_hole _ _⟩
    | node sym pos sub sibs ih =>
      cases sym with
      | a => exact Fin.elim0 pos
      | b => exact Fin.elim0 pos
      | f =>
        right; right
        have hf : ∀ s : ExState, exDBA.evalContext s sub = some .p ∨
            exDBA.evalContext s sub = some .p' ∨ exDBA.evalContext s sub = none →
            exDBA.evalContext s (.node .f pos sub sibs) = none := by
          intro s hs
          rw [DBA.evalContext_node]
          cases hseq : optionSeq (fun j =>
              if h : j = pos then exDBA.evalContext s sub else exDBA.eval (sibs ⟨j, h⟩)) with
          | none => rfl
          | some ws =>
            have hpos : exDBA.evalContext s sub = some (ws pos) := by
              have := (optionSeq_eq_some_iff.mp hseq) pos
              simpa using this
            rcases hs with h1 | h2 | h3
            · have hw : ws pos = .p := Option.some.inj (hpos.symm.trans h1)
              have h01 : pos = 0 ∨ pos = 1 :=
                Fin.cases (Or.inl rfl) (fun j => Fin.cases (Or.inr rfl)
                  (fun k => Fin.elim0 k) j) pos
              rcases h01 with rfl | rfl
              · simp [exDBA, hw]
              · rw [Option.bind_some]; simp only [exDBA, hw]; cases h0 : ws 0 <;> simp
            · have hw : ws pos = .p' := Option.some.inj (hpos.symm.trans h2)
              have h01 : pos = 0 ∨ pos = 1 :=
                Fin.cases (Or.inl rfl) (fun j => Fin.cases (Or.inr rfl)
                  (fun k => Fin.elim0 k) j) pos
              rcases h01 with rfl | rfl
              · simp [exDBA, hw]
              · rw [Option.bind_some]; simp only [exDBA, hw]; cases h0 : ws 0 <;> simp
            · rw [h3] at hpos; cases hpos
        rcases ih with ⟨hp, hp'⟩ | ⟨hp, hp'⟩ | ⟨hp, hp'⟩
        · exact ⟨hf .p (Or.inl hp), hf .p' (Or.inr (Or.inl hp'))⟩
        · exact ⟨hf .p (Or.inr (Or.inl hp)), hf .p' (Or.inl hp')⟩
        · exact ⟨hf .p (Or.inr (Or.inr hp)), hf .p' (Or.inr (Or.inr hp'))⟩
      | g =>
        have hpos : pos = 0 := Fin.cases rfl (fun k => Fin.elim0 k) pos
        subst hpos
        have hg : ∀ s : ExState,
            exDBA.evalContext s (.node .g 0 sub sibs) =
              (exDBA.evalContext s sub).bind (fun r => exDBA.delta .g ![r]) := by
          intro s
          rw [DBA.evalContext_node]
          cases hs : exDBA.evalContext s sub with
          | none =>
            have hnone : optionSeq (fun j : Fin 1 =>
                if h : j = 0 then none else exDBA.eval (sibs ⟨j, h⟩)) = none :=
              optionSeq_eq_none_iff.mpr ⟨0, by simp⟩
            rw [hnone]
            rfl
          | some r =>
            have hsome : optionSeq (fun j : Fin 1 =>
                if h : j = 0 then some r else exDBA.eval (sibs ⟨j, h⟩)) =
                some ![r] := by
              rw [optionSeq_eq_some_iff]
              intro j
              exact Fin.cases (by simp) (fun k => Fin.elim0 k) j
            rw [hsome, Option.bind_some]
            rfl
        rcases ih with ⟨hp, hp'⟩ | ⟨hp, hp'⟩ | ⟨hp, hp'⟩
        · right; left; rw [hg, hg, hp, hp']; exact ⟨rfl, rfl⟩
        · left; rw [hg, hg, hp, hp']; exact ⟨rfl, rfl⟩
        · right; right; rw [hg, hg, hp, hp']; exact ⟨rfl, rfl⟩
  have hstep : ∀ (d : Context exAlphabet), d ≠ .hole →
      exDBA.evalContext .q d = none ∧
      ((exDBA.evalContext .pab d = some .p ∧ exDBA.evalContext .pba d = some .p') ∨
       (exDBA.evalContext .pab d = some .p' ∧ exDBA.evalContext .pba d = some .p) ∨
       (exDBA.evalContext .pab d = none ∧ exDBA.evalContext .pba d = none)) := by
    intro d
    induction d with
    | hole => intro h; exact False.elim (h rfl)
    | node sym pos sub sibs ih =>
      intro _
      cases sub with
      | hole =>
        cases sym with
        | a => exact Fin.elim0 pos
        | b => exact Fin.elim0 pos
        | f =>
          have hnone_f : ∀ s : ExState, s = .q ∨ s = .pab ∨ s = .pba →
              exDBA.evalContext s (.node .f pos .hole sibs) = none := by
            intro s hs
            rw [DBA.evalContext_node]
            cases hseq : optionSeq (fun j =>
                if h : j = pos then exDBA.evalContext s .hole else exDBA.eval (sibs ⟨j, h⟩)) with
            | none => rfl
            | some ws =>
              have hw : ws pos = s := by
                have := (optionSeq_eq_some_iff.mp hseq) pos
                simp only [↓reduceDIte, DBA.evalContext_hole, Option.some.injEq] at this
                exact this.symm
              have h01 : pos = 0 ∨ pos = 1 :=
                Fin.cases (Or.inl rfl) (fun j => Fin.cases (Or.inr rfl)
                  (fun k => Fin.elim0 k) j) pos
              rcases h01 with rfl | rfl <;> rcases hs with rfl | rfl | rfl
              · simp [exDBA, hw]
              · simp [exDBA, hw]
              · simp [exDBA, hw]
              · rw [Option.bind_some]; simp only [exDBA, hw]; cases h0 : ws 0 <;> simp
              · rw [Option.bind_some]; simp only [exDBA, hw]; cases h0 : ws 0 <;> simp
              · rw [Option.bind_some]; simp only [exDBA, hw]; cases h0 : ws 0 <;> simp
          exact ⟨hnone_f .q (Or.inl rfl),
            Or.inr (Or.inr ⟨hnone_f .pab (Or.inr (Or.inl rfl)),
              hnone_f .pba (Or.inr (Or.inr rfl))⟩)⟩
        | g =>
          have hpos : pos = 0 := Fin.cases rfl (fun k => Fin.elim0 k) pos
          subst hpos
          have hg0 : ∀ s : ExState,
              exDBA.evalContext s (.node .g 0 .hole sibs) = exDBA.delta .g ![s] := by
            intro s
            rw [DBA.evalContext_node]
            have hseq : optionSeq (fun j : Fin 1 =>
                if h : j = 0 then exDBA.evalContext s .hole else exDBA.eval (sibs ⟨j, h⟩)) =
                some ![s] := by
              rw [optionSeq_eq_some_iff]
              intro j
              exact Fin.cases (by simp [DBA.evalContext_hole]) (fun k => Fin.elim0 k) j
            rw [hseq, Option.bind_some]
          exact ⟨by rw [hg0]; rfl, Or.inl ⟨by rw [hg0]; rfl, by rw [hg0]; rfl⟩⟩
      | node sym' pos' sub' sibs' =>
        have hne : Context.node sym' pos' sub' sibs' ≠ .hole := by intro h; cases h
        obtain ⟨hq_in, hp_in⟩ := ih hne
        have hcomp : Context.node sym pos (.node sym' pos' sub' sibs') sibs =
            (Context.node sym pos .hole sibs).comp (.node sym' pos' sub' sibs') := by
          simp [Context.comp_node, Context.comp_hole_left]
        rw [hcomp, exDBA.evalContext_comp .q, hq_in, Option.bind_none]
        refine ⟨rfl, ?_⟩
        rw [exDBA.evalContext_comp .pab, exDBA.evalContext_comp .pba]
        rcases hp_in with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2, Option.bind_some, Option.bind_some]
          exact hpair (.node sym pos .hole sibs)
        · rw [h1, h2, Option.bind_some, Option.bind_some]
          rcases hpair (.node sym pos .hole sibs) with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
          · exact Or.inr (Or.inl ⟨b, a⟩)
          · exact Or.inl ⟨b, a⟩
          · exact Or.inr (Or.inr ⟨b, a⟩)
        · rw [h1, h2, Option.bind_none]
          exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  obtain ⟨hq, hp⟩ := hstep c hc
  refine ⟨fun r _ heq => by simp [hq] at heq, ?_⟩
  rintro ⟨⟨r, hr, h1⟩, ⟨r', hr', h2⟩⟩
  rcases hp with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [hb] at h2
    have : r' = .p' := Option.some.inj h2.symm
    subst this
    simp [exDBA] at hr'
  · rw [ha] at h1
    have : r = .p' := Option.some.inj h1.symm
    subst this
    simp [exDBA] at hr
  · simp [ha] at h1

/-- `exDBA.complete` has NO conflicts (`main.tex:586-646`). -/
theorem exDBA_complete_not_hasConflict : ¬ exDBA.complete.HasConflict := by
  intro hconf
  obtain ⟨q, q', q'', hconf'⟩ := exDBA.complete.hasConflict_iff.mp hconf
  obtain ⟨sym, hk, c, p, p', j, hδ1, hδ2, hδ3, ⟨r, hr, hrc⟩, ⟨r', hr', hr'c⟩, hnot⟩ :=
    (exDBA.complete.isConflict_iff q q' q'').mp hconf'
  have hsym : sym = .f := by
    cases sym <;> simp [exAlphabet] at hk ⊢
  subst hsym
  have hp_some : ∀ i, ∃ u : ExState, p i = some u := by
    intro i
    cases hi : p i with
    | none =>
      have htrap := exDBA.complete_isTrapState_none
      have hq_none : q = none := Option.some.inj (hδ1.symm.trans (htrap.delta_eq .f p ⟨i, hi⟩))
      subst hq_none
      exact False.elim (DBA.evalContext_trap_not_final htrap c r hr hrc)
    | some u => exact ⟨u, rfl⟩
  have hp'_some : ∀ i, ∃ u : ExState, p' i = some u := by
    intro i
    cases hi : p' i with
    | none =>
      have htrap := exDBA.complete_isTrapState_none
      have hq'_none : q' = none := Option.some.inj (hδ2.symm.trans (htrap.delta_eq .f p' ⟨i, hi⟩))
      subst hq'_none
      exact False.elim (DBA.evalContext_trap_not_final htrap c r' hr' hr'c)
    | some u => exact ⟨u, rfl⟩
  obtain ⟨u0, hu0⟩ := hp_some 0
  obtain ⟨u1, hu1⟩ := hp_some 1
  obtain ⟨v0, hv0⟩ := hp'_some 0
  obtain ⟨v1, hv1⟩ := hp'_some 1
  have hp_eq : p = ![some u0, some u1] := by
    funext i; exact Fin.cases hu0 (fun l => Fin.cases hu1 (fun k => Fin.elim0 k) l) i
  have hp'_eq : p' = ![some v0, some v1] := by
    funext i; exact Fin.cases hv0 (fun l => Fin.cases hv1 (fun k => Fin.elim0 k) l) i
  subst hp_eq hp'_eq
  have hq_val : q = exDBA.delta .f ![u0, u1] := by
    have hseq : optionSeq ![some u0, some u1] = some ![u0, u1] := by
      rw [optionSeq_eq_some_iff]
      intro i; exact Fin.cases rfl (fun l => Fin.cases rfl (fun k => Fin.elim0 k) l) i
    rw [DBA.complete_delta, hseq, Option.bind_some] at hδ1
    exact (Option.some.inj hδ1).symm
  have hq'_val : q' = exDBA.delta .f ![v0, v1] := by
    have hseq : optionSeq ![some v0, some v1] = some ![v0, v1] := by
      rw [optionSeq_eq_some_iff]
      intro i; exact Fin.cases rfl (fun l => Fin.cases rfl (fun k => Fin.elim0 k) l) i
    rw [DBA.complete_delta, hseq, Option.bind_some] at hδ2
    exact (Option.some.inj hδ2).symm
  have hu_ab : (u0 = .qa ∨ u0 = .qb) ∧ (u1 = .qa ∨ u1 = .qb) := by
    cases u0 <;> cases u1 <;>
      dsimp only [exDBA, Matrix.cons_val_zero, Matrix.cons_val_one] at hq_val
    all_goals first
      | exact ⟨Or.inl rfl, Or.inl rfl⟩
      | exact ⟨Or.inl rfl, Or.inr rfl⟩
      | exact ⟨Or.inr rfl, Or.inl rfl⟩
      | exact ⟨Or.inr rfl, Or.inr rfl⟩
      | (subst hq_val; exact False.elim (DBA.evalContext_trap_not_final
          exDBA.complete_isTrapState_none c r hr hrc))
  have hv_ab : (v0 = .qa ∨ v0 = .qb) ∧ (v1 = .qa ∨ v1 = .qb) := by
    cases v0 <;> cases v1 <;>
      dsimp only [exDBA, Matrix.cons_val_zero, Matrix.cons_val_one] at hq'_val
    all_goals first
      | exact ⟨Or.inl rfl, Or.inl rfl⟩
      | exact ⟨Or.inl rfl, Or.inr rfl⟩
      | exact ⟨Or.inr rfl, Or.inl rfl⟩
      | exact ⟨Or.inr rfl, Or.inr rfl⟩
      | (subst hq'_val; exact False.elim (DBA.evalContext_trap_not_final
          exDBA.complete_isTrapState_none c r' hr' hr'c))
  by_cases hc : c = .hole
  · subst hc
    have hj01 : j = 0 ∨ j = 1 :=
      Fin.cases (Or.inl rfl) (fun l => Fin.cases (Or.inr rfl) (fun k => Fin.elim0 k) l) j
    have hq''_final : q'' ∈ exDBA.complete.final := by
      rcases hj01 with rfl | rfl
      · simp only [Matrix.cons_val_zero] at hδ3
        have hupd : Function.update (![some u0, some u1]) 0 (some v0) = ![some v0, some u1] := by
          funext i; exact Fin.cases rfl (fun l => Fin.cases rfl (fun k => Fin.elim0 k) l) i
        rw [hupd, DBA.complete_delta] at hδ3
        have hseq : optionSeq ![some v0, some u1] = some ![v0, u1] := by
          rw [optionSeq_eq_some_iff]
          intro i; exact Fin.cases rfl (fun l => Fin.cases rfl (fun k => Fin.elim0 k) l) i
        rw [hseq, Option.bind_some] at hδ3
        rw [← Option.some.inj hδ3, DBA.complete_final]
        rcases hv_ab.1 with rfl | rfl <;> rcases hu_ab.2 with rfl | rfl <;>
          simp [exDBA]
      · simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hδ3
        have hupd : Function.update (![some u0, some u1]) 1 (some v1) = ![some u0, some v1] := by
          funext i; exact Fin.cases rfl (fun l => Fin.cases rfl (fun k => Fin.elim0 k) l) i
        rw [hupd, DBA.complete_delta] at hδ3
        have hseq : optionSeq ![some u0, some v1] = some ![u0, v1] := by
          rw [optionSeq_eq_some_iff]
          intro i; exact Fin.cases rfl (fun l => Fin.cases rfl (fun k => Fin.elim0 k) l) i
        rw [hseq, Option.bind_some] at hδ3
        rw [← Option.some.inj hδ3, DBA.complete_final]
        rcases hu_ab.1 with rfl | rfl <;> rcases hv_ab.2 with rfl | rfl <;>
          simp [exDBA]
    exact hnot q'' hq''_final (DBA.evalContext_hole _ _)
  · obtain ⟨hq_rej, hnot_both⟩ := exDBA_evalContext_nonhole c hc
    rw [DBA.complete_final] at hr hr'
    obtain ⟨rf, hrf, rfl⟩ := hr
    obtain ⟨rf', hrf', rfl⟩ := hr'
    have hneq_q : ∀ s : ExState, q = some s → s ≠ .q := by
      intro s hs hsq
      subst hs hsq
      rw [exDBA.complete_evalContext_some] at hrc
      exact hq_rej rf hrf (Option.some.inj hrc)
    have hneq_q' : ∀ s : ExState, q' = some s → s ≠ .q := by
      intro s hs hsq
      subst hs hsq
      rw [exDBA.complete_evalContext_some] at hr'c
      exact hq_rej rf' hrf' (Option.some.inj hr'c)
    have hu_pair : (u0 = .qa ∧ u1 = .qb ∧ q = some .pab) ∨
        (u0 = .qb ∧ u1 = .qa ∧ q = some .pba) := by
      rcases hu_ab.1 with rfl | rfl <;> rcases hu_ab.2 with rfl | rfl <;>
        dsimp only [exDBA, Matrix.cons_val_zero, Matrix.cons_val_one] at hq_val
      · exact False.elim (hneq_q .q hq_val rfl)
      · exact Or.inl ⟨rfl, rfl, hq_val⟩
      · exact Or.inr ⟨rfl, rfl, hq_val⟩
      · exact False.elim (hneq_q .q hq_val rfl)
    have hv_pair : (v0 = .qa ∧ v1 = .qb ∧ q' = some .pab) ∨
        (v0 = .qb ∧ v1 = .qa ∧ q' = some .pba) := by
      rcases hv_ab.1 with rfl | rfl <;> rcases hv_ab.2 with rfl | rfl <;>
        dsimp only [exDBA, Matrix.cons_val_zero, Matrix.cons_val_one] at hq'_val
      · exact False.elim (hneq_q' .q hq'_val rfl)
      · exact Or.inl ⟨rfl, rfl, hq'_val⟩
      · exact Or.inr ⟨rfl, rfl, hq'_val⟩
      · exact False.elim (hneq_q' .q hq'_val rfl)
    have heq_uv : u0 = v0 ∧ u1 = v1 := by
      rcases hu_pair with ⟨rfl, rfl, hq1⟩ | ⟨rfl, rfl, hq1⟩ <;>
        rcases hv_pair with ⟨rfl, rfl, hq2⟩ | ⟨rfl, rfl, hq2⟩
      · exact ⟨rfl, rfl⟩
      · subst hq1 hq2
        rw [exDBA.complete_evalContext_some] at hrc hr'c
        exact False.elim (hnot_both ⟨⟨rf, hrf, Option.some.inj hrc⟩,
          ⟨rf', hrf', Option.some.inj hr'c⟩⟩)
      · subst hq1 hq2
        rw [exDBA.complete_evalContext_some] at hrc hr'c
        exact False.elim (hnot_both ⟨⟨rf', hrf', Option.some.inj hr'c⟩,
          ⟨rf, hrf, Option.some.inj hrc⟩⟩)
      · exact ⟨rfl, rfl⟩
    rcases heq_uv with ⟨rfl, rfl⟩
    have hupd_self : Function.update (![some u0, some u1]) j (![some u0, some u1] j) =
        ![some u0, some u1] := Function.update_eq_self j _
    rw [hupd_self, hδ1] at hδ3
    have hqq'' : q = q'' := Option.some.inj hδ3
    subst hqq''
    exact hnot (some rf) (by rw [DBA.complete_final]; exact ⟨rf, hrf, rfl⟩) hrc

/-- The language of `exDBA` IS deterministic top-down (witnessed by its associated DTA via
Theorem 1), simultaneously serving as a non-degenerate joint non-vacuity witness for Lemma 2,
Lemma 3, and Theorem 1 (`main.tex:281-317`, `586-646`). -/
theorem exDBA_isDeterministicTopDown : IsDeterministicTopDown exDBA.language := by
  rw [← exDBA.complete_language]
  exact (DBA.complete_isDeterministicTopDown_iff_not_hasConflict exDBA_isReduced).mpr
    exDBA_complete_not_hasConflict

/-- `exDBA` violates the transition-closure property of Leupold and Maneth (FCT 2021):
`δ(f, q_a q_a) = q` and `δ(f, q_b q_b) = q`, yet `δ(f, q_a q_b) ≠ q` and `δ(f, q_b q_a) ≠ q`
(`main.tex:309-317`). -/
theorem exDBA_violates_leupold_maneth :
    exDBA.delta .f ![ExState.qa, .qa] = some .q ∧
    exDBA.delta .f ![ExState.qb, .qb] = some .q ∧
    exDBA.delta .f ![ExState.qa, .qb] ≠ some .q ∧
    exDBA.delta .f ![ExState.qb, .qa] ≠ some .q := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> decide

/-- Verification of the reachable `g`-transitions of the associated DTA `A'` in Example 1
(`main.tex:612-625`; note `main.tex:613, 617` writes `p_1` for `p_{ab}`). -/
theorem exDBA_associatedDTA_g_transitions :
    exDBA.associatedDTA.delta exDBA.final .g = some ![{ExState.pab, .p'}] ∧
    exDBA.associatedDTA.delta {ExState.pab, .p'} .g = some ![{ExState.pba, .p}] ∧
    exDBA.associatedDTA.delta {ExState.pba, .p} .g = some ![{ExState.pab, .p'}] := by
  refine ⟨?_, ?_, ?_⟩
  · rw [DBA.associatedDTA_delta_pos exDBA ⟨.q, by simp [exDBA]⟩
      (by decide : exAlphabet.arity .g ≠ 0)]
    congr 1; funext i
    have hi : i = 0 := Fin.cases rfl (fun k => Fin.elim0 k) i
    subst hi; ext s
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Matrix.cons_val_zero]
    constructor
    · rintro ⟨w, rfl, r, hr, hδ⟩
      dsimp only [exDBA] at hδ
      cases hw : w 0 <;> rw [hw] at hδ <;> cases hδ
      all_goals first
        | exact Or.inl rfl
        | exact Or.inr rfl
        | (simp [exDBA] at hr)
    · rintro (rfl | rfl)
      · exact ⟨![.pab], rfl, .p, by simp [exDBA], rfl⟩
      · exact ⟨![.p'], rfl, .p, by simp [exDBA], rfl⟩
  · rw [DBA.associatedDTA_delta_pos exDBA ⟨.pab, Or.inl rfl⟩
      (by decide : exAlphabet.arity .g ≠ 0)]
    congr 1; funext i
    have hi : i = 0 := Fin.cases rfl (fun k => Fin.elim0 k) i
    subst hi; ext s
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Matrix.cons_val_zero]
    constructor
    · rintro ⟨w, rfl, r, hr, hδ⟩
      dsimp only [exDBA] at hδ
      cases hw : w 0 <;> rw [hw] at hδ <;> cases hδ
      all_goals first
        | exact Or.inl rfl
        | exact Or.inr rfl
        | (rcases hr with h | h <;> cases h)
    · rintro (rfl | rfl)
      · exact ⟨![.pba], rfl, .p', Or.inr rfl, rfl⟩
      · exact ⟨![.p], rfl, .p', Or.inr rfl, rfl⟩
  · rw [DBA.associatedDTA_delta_pos exDBA ⟨.pba, Or.inl rfl⟩
      (by decide : exAlphabet.arity .g ≠ 0)]
    congr 1; funext i
    have hi : i = 0 := Fin.cases rfl (fun k => Fin.elim0 k) i
    subst hi; ext s
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Matrix.cons_val_zero]
    constructor
    · rintro ⟨w, rfl, r, hr, hδ⟩
      dsimp only [exDBA] at hδ
      cases hw : w 0 <;> rw [hw] at hδ <;> cases hδ
      all_goals first
        | exact Or.inl rfl
        | exact Or.inr rfl
        | (rcases hr with h | h <;> cases h)
    · rintro (rfl | rfl)
      · exact ⟨![.pab], rfl, .p, Or.inr rfl, rfl⟩
      · exact ⟨![.p'], rfl, .p, Or.inr rfl, rfl⟩

/-- Verification of the reachable `f`-transitions of the associated DTA `A'` in Example 1
(`main.tex:632-641`; note `main.tex:638` writes `{p_a}` for `{q_a}`). -/
theorem exDBA_associatedDTA_f_transitions :
    exDBA.associatedDTA.delta exDBA.final .f = some ![{ExState.qa, .qb}, {ExState.qa, .qb}] ∧
    exDBA.associatedDTA.delta {ExState.pab, .p'} .f = some ![{ExState.qa}, {ExState.qb}] ∧
    exDBA.associatedDTA.delta {ExState.pba, .p} .f = some ![{ExState.qb}, {ExState.qa}] := by
  refine ⟨?_, ?_, ?_⟩
  · rw [DBA.associatedDTA_delta_pos exDBA ⟨.q, by simp [exDBA]⟩
      (by decide : exAlphabet.arity .f ≠ 0)]
    congr 1; funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.elim0 k) j) i
    · ext s
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
        Matrix.cons_val_zero]
      constructor
      · rintro ⟨w, rfl, r, _, hδ⟩
        dsimp only [exDBA] at hδ
        cases h0 : w 0 <;> cases h1 : w 1 <;> rw [h0, h1] at hδ <;> cases hδ
        all_goals first | exact Or.inl rfl | exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨![.qa, .qa], rfl, .q, by simp [exDBA], rfl⟩
        · exact ⟨![.qb, .qb], rfl, .q, by simp [exDBA], rfl⟩
    · ext s
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
        Matrix.cons_val_succ, Matrix.cons_val_zero]
      constructor
      · rintro ⟨w, rfl, r, _, hδ⟩
        dsimp only [exDBA] at hδ
        cases h0 : w 0 <;> cases h1 : w 1 <;> rw [h0, h1] at hδ <;> cases hδ
        all_goals first | exact Or.inl h1 | exact Or.inr h1
      · rintro (rfl | rfl)
        · exact ⟨![.qa, .qa], rfl, .q, by simp [exDBA], rfl⟩
        · exact ⟨![.qb, .qb], rfl, .q, by simp [exDBA], rfl⟩
  · rw [DBA.associatedDTA_delta_pos exDBA ⟨.pab, Or.inl rfl⟩
      (by decide : exAlphabet.arity .f ≠ 0)]
    congr 1; funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.elim0 k) j) i
    · ext s
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Matrix.cons_val_zero]
      constructor
      · rintro ⟨w, rfl, r, hr, hδ⟩
        dsimp only [exDBA] at hδ
        cases h0 : w 0 <;> cases h1 : w 1 <;> rw [h0, h1] at hδ <;> cases hδ
        all_goals (rcases hr with h | h <;> cases h)
      · rintro rfl
        exact ⟨![.qa, .qb], rfl, .pab, Or.inl rfl, rfl⟩
    · ext s
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Matrix.cons_val_succ,
        Matrix.cons_val_zero]
      constructor
      · rintro ⟨w, rfl, r, hr, hδ⟩
        dsimp only [exDBA] at hδ
        cases h0 : w 0 <;> cases h1 : w 1 <;> rw [h0, h1] at hδ <;> cases hδ
        all_goals first
          | exact h1
          | (rcases hr with h | h <;> cases h)
      · rintro rfl
        exact ⟨![.qa, .qb], rfl, .pab, Or.inl rfl, rfl⟩
  · rw [DBA.associatedDTA_delta_pos exDBA ⟨.pba, Or.inl rfl⟩
      (by decide : exAlphabet.arity .f ≠ 0)]
    congr 1; funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.elim0 k) j) i
    · ext s
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Matrix.cons_val_zero]
      constructor
      · rintro ⟨w, rfl, r, hr, hδ⟩
        dsimp only [exDBA] at hδ
        cases h0 : w 0 <;> cases h1 : w 1 <;> rw [h0, h1] at hδ <;> cases hδ
        all_goals (rcases hr with h | h <;> cases h)
      · rintro rfl
        exact ⟨![.qb, .qa], rfl, .pba, Or.inl rfl, rfl⟩
    · ext s
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Matrix.cons_val_succ,
        Matrix.cons_val_zero]
      constructor
      · rintro ⟨w, rfl, r, hr, hδ⟩
        dsimp only [exDBA] at hδ
        cases h0 : w 0 <;> cases h1 : w 1 <;> rw [h0, h1] at hδ <;> cases hδ
        all_goals first
          | exact h1
          | (rcases hr with h | h <;> cases h)
      · rintro rfl
        exact ⟨![.qb, .qa], rfl, .pba, Or.inl rfl, rfl⟩

end Papers.arxiv_2306_00573

end
