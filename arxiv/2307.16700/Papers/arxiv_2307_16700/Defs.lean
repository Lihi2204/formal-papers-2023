module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Pighizzini, Luca Prigioniero,
   "Forgetting 1-Limited Automata", arXiv:2307.16700, https://arxiv.org/abs/2307.16700, DOI:
   https://doi.org/10.4204/EPTCS.388.10. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Computability.Language
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Relation

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Forgetting 1-Limited Automata

This module defines the fundamental automata models and tape semantics from Section 2
(`sec:prel`) of Giovanni Pighizzini and Luca Prigioniero, *Forgetting 1-Limited Automata*
(`arXiv:2307.16700`).

## Main definitions

- `BinSym`: the binary alphabet `{a, b}` used in the witness languages `L_{n,ℓ}`, `J_{n,ℓ}`,
  `E_n`, and `H_{n,ℓ}`.
- `Dir`: head movement direction (`left` for `-1`, `right` for `+1`).
- `WorkSym` and `TwoWaySym`: work alphabets with left/right end-markers `▷`, `◁` and (for
  forgetting 1-limited automata) the unique forgetting symbol `Z`.
- `ForgettingLA`: forgetting 1-limited automata (`F-1-LA`) with genuine tape configurations
  `FConfig`, single-step transition relation `ForgettingLA.Step`, accepted language
  `ForgettingLA.accepts`, determinism (`ForgettingLA.IsDeterministic`), sweeping
  (`ForgettingLA.IsSweeping`), and first-sweep-only nondeterminism
  (`ForgettingLA.NondetOnlyFirstSweep`).
- `TwoWayFA`: two-way finite automata (`2NFA` / `2DFA`) with end-markers and identical
  acceptance semantics (`TwoWayFA.Step`, `TwoWayFA.accepts`, `TwoWayFA.IsDeterministic`,
  `TwoWayFA.IsSweeping`, `TwoWayFA.NondetOnlyFirstSweep`).
- `frozenTape`: tape contents when the first `k` input cells have been overwritten with `Z`,
  together with the frontier invariant proved for all reachable `ForgettingLA` configurations.
-/

public section

namespace Papers.arxiv_2307_16700

/-- The binary alphabet `{a, b}` used throughout the paper's witness language families. -/
inductive BinSym : Type
  | a : BinSym
  | b : BinSym
  deriving DecidableEq

/-- Equivalence between `Bool` and `BinSym`. -/
def binSymEquivBool : BinSym ≃ Bool where
  toFun
    | .a => false
    | .b => true
  invFun
    | false => .a
    | true => .b
  left_inv x := by cases x <;> rfl
  right_inv b := by cases b <;> rfl

instance : Fintype BinSym := Fintype.ofEquiv Bool binSymEquivBool.symm

/-- Number of occurrences of `BinSym.a` in a binary word (`|w|_a`). -/
def countA (w : List BinSym) : ℕ :=
  w.count .a

@[simp]
theorem countA_nil : countA [] = 0 := by simp [countA]

@[simp]
theorem countA_cons_a (w : List BinSym) : countA (.a :: w) = countA w + 1 := by
  simp [countA]

@[simp]
theorem countA_cons_b (w : List BinSym) : countA (.b :: w) = countA w := by
  simp [countA]

@[simp]
theorem countA_append (u v : List BinSym) : countA (u ++ v) = countA u + countA v := by
  simp [countA]

@[simp]
theorem countA_replicate_a (k : ℕ) : countA (List.replicate k .a) = k := by
  simp [countA]

@[simp]
theorem countA_replicate_b (k : ℕ) : countA (List.replicate k .b) = 0 := by
  simp [countA, List.count_replicate]

@[simp]
theorem card_binSym : Fintype.card BinSym = 2 := by
  rw [Fintype.card_congr binSymEquivBool, Fintype.card_bool]

/-- Head movement direction: `left` (`-1`) or `right` (`+1`). -/
inductive Dir : Type
  | left : Dir
  | right : Dir
  deriving DecidableEq

/-- Equivalence between `Bool` and `Dir`. -/
def dirEquivBool : Dir ≃ Bool where
  toFun
    | .left => false
    | .right => true
  invFun
    | false => .left
    | true => .right
  left_inv d := by cases d <;> rfl
  right_inv b := by cases b <;> rfl

instance : Fintype Dir := Fintype.ofEquiv Bool dirEquivBool.symm

/-- Integer displacement associated with a head movement direction. -/
def Dir.toInt : Dir → ℤ
  | .left => -1
  | .right => 1

@[simp]
theorem Dir.toInt_left : Dir.left.toInt = -1 := by simp [Dir.toInt]

@[simp]
theorem Dir.toInt_right : Dir.right.toInt = 1 := by simp [Dir.toInt]

/-- Work alphabet `Γ = α ∪ {Z, ▷, ◁}` of a forgetting 1-limited automaton over `α`. -/
inductive WorkSym (α : Type*) : Type _
  | lend : WorkSym α
  | rend : WorkSym α
  | forgot : WorkSym α
  | input (a : α) : WorkSym α
  deriving DecidableEq

/-- Tape alphabet `α ∪ {▷, ◁}` of a two-way finite automaton with end-markers. -/
inductive TwoWaySym (α : Type*) : Type _
  | lend : TwoWaySym α
  | rend : TwoWaySym α
  | input (a : α) : TwoWaySym α
  deriving DecidableEq

/-- Tape contents on input `w` when cells `1, ..., k` have been frozen (overwritten by `Z`).
Cell `0` holds `▷`, cells `1..min k |w|` hold `Z`, cells `(k+1)..|w|` hold the remaining input
symbols, and cell `|w| + 1` holds `◁`. -/
def frozenTape {α : Type*} (w : List α) (k : ℕ) (i : ℕ) : WorkSym α :=
  if h0 : i = 0 then .lend
  else if hl : i ≤ w.length then
    if i ≤ k then .forgot
    else .input (w[i - 1]'(by omega))
  else .rend

/-- Initial tape of a forgetting 1-limited automaton on input `w`: `▷ w ◁`. -/
def initTape {α : Type*} (w : List α) : ℕ → WorkSym α :=
  frozenTape w 0

@[simp]
theorem frozenTape_zero_pos {α : Type*} (w : List α) (k : ℕ) :
    frozenTape w k 0 = .lend := by
  simp [frozenTape]

theorem frozenTape_of_le {α : Type*} (w : List α) {k i : ℕ}
    (hi1 : 1 ≤ i) (hil : i ≤ w.length) (hik : i ≤ k) :
    frozenTape w k i = .forgot := by
  have hi0 : i ≠ 0 := by omega
  simp [frozenTape, hi0, hil, hik]

theorem frozenTape_of_gt {α : Type*} (w : List α) {k i : ℕ}
    (hil : i ≤ w.length) (hik : k < i) :
    frozenTape w k i = .input (w[i - 1]'(by omega)) := by
  have hi0 : i ≠ 0 := by omega
  have hnot : ¬ i ≤ k := by omega
  simp [frozenTape, hi0, hil, hnot]

theorem frozenTape_rend {α : Type*} (w : List α) (k : ℕ) {i : ℕ} (hi : w.length < i) :
    frozenTape w k i = .rend := by
  have hi0 : i ≠ 0 := by omega
  have hnot : ¬ i ≤ w.length := by omega
  simp [frozenTape, hi0, hnot]

theorem frozenTape_update_of_le {α : Type*} (w : List α) {k pos : ℕ}
    (h1 : 1 ≤ pos) (hl : pos ≤ w.length) (hk : pos ≤ k) :
    Function.update (frozenTape w k) pos .forgot = frozenTape w k := by
  ext i
  by_cases h : i = pos
  · subst h
    simp [frozenTape_of_le w h1 hl hk]
  · simp [h]

theorem frozenTape_update_succ {α : Type*} (w : List α) {k : ℕ} (hk : k < w.length) :
    Function.update (frozenTape w k) (k + 1) .forgot = frozenTape w (k + 1) := by
  ext i
  by_cases h : i = k + 1
  · subst h
    rw [Function.update_self, frozenTape_of_le w (by omega) (by omega) le_rfl]
  · rw [Function.update_of_ne h]
    by_cases h0 : i = 0
    · subst h0; simp
    · by_cases hl : i ≤ w.length
      · by_cases hik : i ≤ k
        · rw [frozenTape_of_le w (by omega) hl hik,
            frozenTape_of_le w (by omega) hl (by omega)]
        · rw [frozenTape_of_gt w hl (by omega),
            frozenTape_of_gt w hl (by omega)]
      · rw [frozenTape_rend w k (by omega), frozenTape_rend w (k + 1) (by omega)]

theorem initTape_eq_frozenTape_zero {α : Type*} (w : List α) :
    initTape w = frozenTape w 0 := by unfold initTape; rfl

theorem frozenTape_agree_of_prefix {α : Type*} (u v₁ v₂ : List α) {k i : ℕ}
    (hi : i ≤ u.length) :
    frozenTape (u ++ v₁) k i = frozenTape (u ++ v₂) k i := by
  by_cases h0 : i = 0
  · simp [h0]
  · have hlen1 : i ≤ (u ++ v₁).length := by simp; omega
    have hlen2 : i ≤ (u ++ v₂).length := by simp; omega
    by_cases hik : i ≤ k
    · rw [frozenTape_of_le (u ++ v₁) (by omega) hlen1 hik,
        frozenTape_of_le (u ++ v₂) (by omega) hlen2 hik]
    · rw [frozenTape_of_gt (u ++ v₁) hlen1 (by omega),
        frozenTape_of_gt (u ++ v₂) hlen2 (by omega)]
      congr 1
      have hlt : i - 1 < u.length := by omega
      rw [List.getElem_append_left hlt, List.getElem_append_left hlt]

theorem frozenTape_agree_suffix {α : Type*} (u₁ u₂ v : List α) (hlen : u₁.length = u₂.length) :
    frozenTape (u₁ ++ v) u₁.length = frozenTape (u₂ ++ v) u₂.length := by
  ext i
  by_cases h0 : i = 0
  · simp [h0]
  · by_cases hle : i ≤ u₂.length + v.length
    · have hlen1 : i ≤ (u₁ ++ v).length := by simp; omega
      have hlen2 : i ≤ (u₂ ++ v).length := by simp; omega
      by_cases hk : i ≤ u₂.length
      · rw [frozenTape_of_le (u₁ ++ v) (by omega) hlen1 (by omega),
          frozenTape_of_le (u₂ ++ v) (by omega) hlen2 hk]
      · rw [frozenTape_of_gt (u₁ ++ v) hlen1 (by omega),
          frozenTape_of_gt (u₂ ++ v) hlen2 (by omega)]
        congr 1
        have h1 : u₁.length ≤ i - 1 := by omega
        have h2 : u₂.length ≤ i - 1 := by omega
        rw [List.getElem_append_right h1, List.getElem_append_right h2]
        congr 1
        omega
    · have hgt1 : (u₁ ++ v).length < i := by simp; omega
      have hgt2 : (u₂ ++ v).length < i := by simp; omega
      rw [frozenTape_rend (u₁ ++ v) u₁.length hgt1, frozenTape_rend (u₂ ++ v) u₂.length hgt2]

/-- Configuration of a forgetting 1-limited automaton: finite-control state, head position
(`0` for `▷`, `1..|w|` for input cells, `|w|+1` for `◁`, `|w|+2` for accepted past `◁`),
and current tape contents. -/
@[ext]
structure FConfig (α : Type*) (Q : Type*) where
  /-- Current finite-control state. -/
  state : Q
  /-- Current head position on the tape. -/
  pos : ℕ
  /-- Current tape contents. -/
  tape : ℕ → WorkSym α

/-- A forgetting 1-limited automaton (`F-1-LA`) over input alphabet `α` and state set `Q`.
On the first visit to an input cell, its symbol is overwritten with the unique symbol
`WorkSym.forgot` (`Z`); subsequent visits and end-markers leave the tape unchanged. -/
structure ForgettingLA (α : Type*) (Q : Type*) where
  /-- Transition relation mapping `(state, symbol)` to sets of `(nextState, direction)` pairs. -/
  δ : Q → WorkSym α → Set (Q × Dir)
  /-- Initial state `q_I`. -/
  start : Q
  /-- Set of accepting states `F`. -/
  accept : Set Q

namespace ForgettingLA

variable {α : Type*} {Q : Type*}

/-- Initial configuration of `M` on input `w`: state `M.start`, head on cell `1`, tape `▷ w ◁`. -/
def initCfg (M : ForgettingLA α Q) (w : List α) : FConfig α Q :=
  ⟨M.start, 1, initTape w⟩

@[simp]
theorem initCfg_state (M : ForgettingLA α Q) (w : List α) : (M.initCfg w).state = M.start := by
  unfold initCfg; rfl

@[simp]
theorem initCfg_pos (M : ForgettingLA α Q) (w : List α) : (M.initCfg w).pos = 1 := by
  unfold initCfg; rfl

@[simp]
theorem initCfg_tape (M : ForgettingLA α Q) (w : List α) : (M.initCfg w).tape = initTape w := by
  unfold initCfg; rfl

/-- A configuration is accepting when the head has just passed the right end-marker `◁`
(reaching position `|w| + 2`) in a final state `q ∈ M.accept`. -/
def IsAccepting (M : ForgettingLA α Q) (w : List α) (c : FConfig α Q) : Prop :=
  c.pos = w.length + 2 ∧ c.state ∈ M.accept

theorem isAccepting_iff {M : ForgettingLA α Q} {w : List α} {c : FConfig α Q} :
    M.IsAccepting w c ↔ c.pos = w.length + 2 ∧ c.state ∈ M.accept := by
  unfold IsAccepting; rfl

/-- Single computation step of `M` on input `w` in direction `d`. -/
def StepDir (M : ForgettingLA α Q) (w : List α) (d : Dir) (c₁ c₂ : FConfig α Q) : Prop :=
  c₁.pos ≤ w.length + 1 ∧
  (c₂.state, d) ∈ M.δ c₁.state (c₁.tape c₁.pos) ∧
  (match d with
    | .left => 0 < c₁.pos ∧ c₂.pos = c₁.pos - 1
    | .right => c₂.pos = c₁.pos + 1) ∧
  c₂.tape =
    if 1 ≤ c₁.pos ∧ c₁.pos ≤ w.length then
      Function.update c₁.tape c₁.pos .forgot
    else
      c₁.tape

theorem stepDir_iff {M : ForgettingLA α Q} {w : List α} {d : Dir} {c₁ c₂ : FConfig α Q} :
    M.StepDir w d c₁ c₂ ↔
      c₁.pos ≤ w.length + 1 ∧
      (c₂.state, d) ∈ M.δ c₁.state (c₁.tape c₁.pos) ∧
      (match d with
        | .left => 0 < c₁.pos ∧ c₂.pos = c₁.pos - 1
        | .right => c₂.pos = c₁.pos + 1) ∧
      c₂.tape =
        if 1 ≤ c₁.pos ∧ c₁.pos ≤ w.length then
          Function.update c₁.tape c₁.pos .forgot
        else
          c₁.tape := by
  unfold StepDir; rfl

/-- Single computation step of `M` on input `w`. -/
def Step (M : ForgettingLA α Q) (w : List α) (c₁ c₂ : FConfig α Q) : Prop :=
  ∃ d : Dir, M.StepDir w d c₁ c₂

theorem step_iff {M : ForgettingLA α Q} {w : List α} {c₁ c₂ : FConfig α Q} :
    M.Step w c₁ c₂ ↔ ∃ d : Dir, M.StepDir w d c₁ c₂ := by
  unfold Step; rfl

/-- Multi-step reachability of `M` on input `w`. -/
abbrev Reaches (M : ForgettingLA α Q) (w : List α) : FConfig α Q → FConfig α Q → Prop :=
  Relation.ReflTransGen (M.Step w)

/-- The language accepted by a forgetting 1-limited automaton `M`. -/
def accepts (M : ForgettingLA α Q) : Language α :=
  { w | ∃ c, M.Reaches w (M.initCfg w) c ∧ M.IsAccepting w c }

theorem mem_accepts {M : ForgettingLA α Q} {w : List α} :
    w ∈ M.accepts ↔ ∃ c, M.Reaches w (M.initCfg w) c ∧ M.IsAccepting w c := by
  unfold accepts; rfl

/-- Determinism (`D-F-1-LA`): every `(q, σ)` has at most one outgoing transition. -/
def IsDeterministic (M : ForgettingLA α Q) : Prop :=
  ∀ q s, (M.δ q s).Subsingleton

theorem isDeterministic_iff {M : ForgettingLA α Q} :
    M.IsDeterministic ↔ ∀ q s, (M.δ q s).Subsingleton := by
  unfold IsDeterministic; rfl

/-- A forgetting 1-limited automaton is *sweeping* if on every computation starting from an
initial configuration, head movement direction can change only at the end-markers (`0` or
`|w| + 1`). -/
def IsSweeping (M : ForgettingLA α Q) : Prop :=
  ∀ w c₁ c₂ c₃ d₁ d₂,
    M.Reaches w (M.initCfg w) c₁ →
    M.StepDir w d₁ c₁ c₂ →
    M.StepDir w d₂ c₂ c₃ →
    1 ≤ c₂.pos → c₂.pos ≤ w.length → d₁ = d₂

theorem isSweeping_iff {M : ForgettingLA α Q} :
    M.IsSweeping ↔
      ∀ w c₁ c₂ c₃ d₁ d₂,
        M.Reaches w (M.initCfg w) c₁ →
        M.StepDir w d₁ c₁ c₂ →
        M.StepDir w d₂ c₂ c₃ →
        1 ≤ c₂.pos → c₂.pos ≤ w.length → d₁ = d₂ := by
  unfold IsSweeping; rfl

/-- `M` uses nondeterministic transitions only during the first sweep (i.e., once the head has
visited the right end-marker `|w| + 1`, every subsequent reachable configuration has at most
one outgoing transition). -/
def NondetOnlyFirstSweep (M : ForgettingLA α Q) : Prop :=
  ∀ w c₁ c₂,
    M.Reaches w (M.initCfg w) c₁ →
    c₁.pos = w.length + 1 →
    M.Reaches w c₁ c₂ →
    c₂.pos ≤ w.length + 1 →
    (M.δ c₂.state (c₂.tape c₂.pos)).Subsingleton

theorem nondetOnlyFirstSweep_iff {M : ForgettingLA α Q} :
    M.NondetOnlyFirstSweep ↔
      ∀ w c₁ c₂,
        M.Reaches w (M.initCfg w) c₁ →
        c₁.pos = w.length + 1 →
        M.Reaches w c₁ c₂ →
        c₂.pos ≤ w.length + 1 →
        (M.δ c₂.state (c₂.tape c₂.pos)).Subsingleton := by
  unfold NondetOnlyFirstSweep; rfl

/-- Frontier invariant for `ForgettingLA` configurations: either the head has passed `◁` with
all input cells frozen, or there is a frontier `k ≤ |w|` such that cells `1..k` are frozen,
cells `(k+1)..|w|` are untouched, and `pos ≤ k + 1`. -/
def HasFrontier (w : List α) (c : FConfig α Q) : Prop :=
  (∃ k ≤ w.length, c.tape = frozenTape w k ∧ c.pos ≤ k + 1) ∨
  (c.pos = w.length + 2 ∧ c.tape = frozenTape w w.length)

theorem hasFrontier_iff {w : List α} {c : FConfig α Q} :
    HasFrontier w c ↔
      (∃ k ≤ w.length, c.tape = frozenTape w k ∧ c.pos ≤ k + 1) ∨
      (c.pos = w.length + 2 ∧ c.tape = frozenTape w w.length) := by
  unfold HasFrontier; rfl

theorem hasFrontier_initCfg (M : ForgettingLA α Q) (w : List α) :
    HasFrontier w (M.initCfg w) :=
  Or.inl ⟨0, Nat.zero_le _, rfl, by simp [initCfg]⟩

theorem hasFrontier_step {M : ForgettingLA α Q} {w : List α} {c₁ c₂ : FConfig α Q}
    (h1 : HasFrontier w c₁) (hstep : M.Step w c₁ c₂) : HasFrontier w c₂ := by
  obtain ⟨d, hpos1, _, hmove, htape⟩ := hstep
  rcases h1 with ⟨k, hkw, htp, hpk⟩ | ⟨hpos2, _⟩
  · by_cases h0 : c₁.pos = 0
    · left
      refine ⟨k, hkw, ?_, ?_⟩
      · rw [htape, htp]
        simp [h0]
      · cases d with
        | left => omega
        | right => simp only at hmove; omega
    · by_cases hlt : c₁.pos ≤ w.length
      · have h1le : 1 ≤ c₁.pos := by omega
        by_cases hlek : c₁.pos ≤ k
        · left
          refine ⟨k, hkw, ?_, ?_⟩
          · rw [htape, ite_eq_left ⟨h1le, hlt⟩, htp,
              frozenTape_update_of_le w h1le hlt hlek]
          · cases d <;> simp only at hmove <;> omega
        · have heq : c₁.pos = k + 1 := by omega
          have hklt : k < w.length := by omega
          left
          refine ⟨k + 1, by omega, ?_, ?_⟩
          · rw [htape, ite_eq_left ⟨h1le, hlt⟩, htp, heq,
              frozenTape_update_succ w hklt]
          · cases d <;> simp only at hmove <;> omega
      · have heq : c₁.pos = w.length + 1 := by omega
        have hkw_eq : k = w.length := by omega
        subst hkw_eq
        cases d with
        | left =>
          left
          refine ⟨w.length, le_rfl, ?_, ?_⟩
          · rw [htape, ite_eq_right (fun h => by omega), htp]
          · simp only at hmove; omega
        | right =>
          right
          refine ⟨by simp only at hmove; omega, ?_⟩
          rw [htape, ite_eq_right (fun h => by omega), htp]
  · omega

theorem hasFrontier_of_reaches {M : ForgettingLA α Q} {w : List α} {c : FConfig α Q}
    (h : M.Reaches w (M.initCfg w) c) : HasFrontier w c := by
  induction h with
  | refl => exact hasFrontier_initCfg M w
  | tail _ hstep ih => exact hasFrontier_step ih hstep

/-- Exact step determinism for a deterministic `ForgettingLA`. -/
theorem step_deterministic {M : ForgettingLA α Q} (hdet : M.IsDeterministic) {w : List α}
    {c c₁ c₂ : FConfig α Q} (h1 : M.Step w c c₁) (h2 : M.Step w c c₂) : c₁ = c₂ := by
  obtain ⟨d₁, -, hδ₁, hmv₁, htp₁⟩ := h1
  obtain ⟨d₂, -, hδ₂, hmv₂, htp₂⟩ := h2
  have heq := hdet c.state (c.tape c.pos) hδ₁ hδ₂
  have hst : c₁.state = c₂.state := congrArg Prod.fst heq
  have hd : d₁ = d₂ := congrArg Prod.snd heq
  subst hd
  have hpos : c₁.pos = c₂.pos := by
    cases d₁ <;> simp only at hmv₁ hmv₂ <;> omega
  exact FConfig.ext hst hpos (htp₁.trans htp₂.symm)

/-- A concrete run of `M` on `w` of length `T`: a sequence `f : Fin (T + 1) → FConfig α Q`
where consecutive configurations are linked by `M.Step w`. -/
structure Run (M : ForgettingLA α Q) (w : List α) (T : ℕ) where
  /-- Configuration at each time step `0 ≤ t ≤ T`. -/
  cfg : Fin (T + 1) → FConfig α Q
  /-- Validity of each transition step. -/
  step_valid : ∀ t : Fin T, M.Step w (cfg t.castSucc) (cfg t.succ)

theorem reaches_iff_exists_run {M : ForgettingLA α Q} {w : List α} {c₁ c₂ : FConfig α Q} :
    M.Reaches w c₁ c₂ ↔
      ∃ (T : ℕ) (r : M.Run w T), r.cfg 0 = c₁ ∧ r.cfg (Fin.last T) = c₂ := by
  constructor
  · intro h
    induction h with
    | refl =>
      exact ⟨0, ⟨fun _ => c₁, fun t => Fin.elim0 t⟩, rfl, rfl⟩
    | @tail b c _ hstep ih =>
      obtain ⟨T, r, h0, hlast⟩ := ih
      refine ⟨T + 1, ⟨fun i =>
        if h : i.val ≤ T then r.cfg ⟨i.val, Nat.lt_succ_of_le h⟩ else c, ?_⟩, ?_, ?_⟩
      · intro t
        by_cases hlt : t.val < T
        · have h1 : t.castSucc.val ≤ T := by simp; omega
          have h2 : t.succ.val ≤ T := by simp; omega
          simp only [h1, h2, ↓reduceDIte]
          exact r.step_valid ⟨t.val, hlt⟩
        · have heq : t.val = T := by omega
          have h1 : t.castSucc.val ≤ T := by simp; omega
          have h2 : ¬ t.succ.val ≤ T := by simp; omega
          simp only [h1, ↓reduceDIte, h2]
          have hcfg : r.cfg ⟨t.castSucc.val, Nat.lt_succ_of_le h1⟩ = r.cfg (Fin.last T) := by
            congr 1; ext; simpa [Fin.last] using heq
          rw [hcfg, hlast]
          exact hstep
      · simpa using h0
      · simp [Fin.last]
  · rintro ⟨T, r, h0, hlast⟩
    suffices ∀ k (hk : k ≤ T), M.Reaches w (r.cfg 0) (r.cfg ⟨k, Nat.lt_succ_of_le hk⟩) by
      rw [← h0, ← hlast]
      exact this T le_rfl
    intro k hk
    induction k with
    | zero => exact .refl
    | succ k ih =>
      exact .tail (ih (Nat.le_of_succ_le hk)) (r.step_valid ⟨k, hk⟩)

/-- Every `Run` starting from `initCfg` obeys the frontier invariant at every time step. -/
theorem Run.hasFrontier {M : ForgettingLA α Q} {w : List α} {T : ℕ} (r : M.Run w T)
    (h0 : r.cfg 0 = M.initCfg w) (t : Fin (T + 1)) : HasFrontier w (r.cfg t) := by
  apply hasFrontier_of_reaches (M := M)
  rw [reaches_iff_exists_run]
  refine ⟨t.val, ⟨fun i => r.cfg ⟨i.val, by omega⟩, fun i => ?_⟩, h0, rfl⟩
  exact r.step_valid ⟨i.val, by omega⟩

/-- Helper: two frozen tapes of `w` with frontiers `k₁, k₂ ≤ w.length` agree iff `k₁ = k₂`. -/
private lemma frozenTape_inj {w : List α} {k₁ k₂ : ℕ}
    (hk₁ : k₁ ≤ w.length) (hk₂ : k₂ ≤ w.length) (heq : frozenTape w k₁ = frozenTape w k₂) :
    k₁ = k₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hval := congrFun heq (k₁ + 1)
    rw [frozenTape_of_gt w (by omega) (by omega),
      frozenTape_of_le w (by omega) (by omega) (by omega)] at hval
    cases hval
  · have hval := congrFun heq (k₂ + 1)
    rw [frozenTape_of_le w (by omega) (by omega) (by omega),
      frozenTape_of_gt w (by omega) (by omega)] at hval
    cases hval

/-- The frontier `k` along a run can never exceed `max_{s < t} pos(s)`. In particular, before
the first time a run reaches position `m + 1`, its tape equals `frozenTape w k` for some `k ≤ m`. -/
theorem Run.frontier_le_of_pos_le {M : ForgettingLA α Q} {w : List α} {T m : ℕ}
    (r : M.Run w T) (h0 : r.cfg 0 = M.initCfg w)
    (t : Fin (T + 1)) (hstay : ∀ s : Fin (T + 1), s < t → (r.cfg s).pos ≤ m) :
    ∃ k ≤ m, (r.cfg t).tape = frozenTape w k := by
  induction t using Fin.induction with
  | zero =>
    exact ⟨0, Nat.zero_le _, by rw [h0]; rfl⟩
  | succ i ih =>
    have hstay_i : ∀ s : Fin (T + 1), s < i.castSucc → (r.cfg s).pos ≤ m :=
      fun s hs => hstay s (lt_trans hs (Fin.castSucc_lt_succ (i := i)))
    obtain ⟨k, hkm, htp⟩ := ih hstay_i
    have hpos_i : (r.cfg i.castSucc).pos ≤ m := hstay i.castSucc (Fin.castSucc_lt_succ (i := i))
    obtain ⟨d, _, _, _, htp_succ⟩ := r.step_valid i
    by_cases h1 : 1 ≤ (r.cfg i.castSucc).pos ∧ (r.cfg i.castSucc).pos ≤ w.length
    · have hhf := r.hasFrontier h0 i.castSucc
      rcases hhf with ⟨k', hk'w, htp', hpk'⟩ | ⟨hpos2, _⟩
      · have hkk' : frozenTape w k = frozenTape w k' := htp.symm.trans htp'
        by_cases hpos_le : (r.cfg i.castSucc).pos ≤ k'
        · refine ⟨k, hkm, ?_⟩
          rw [htp_succ, ite_eq_left h1, htp',
            frozenTape_update_of_le w h1.1 h1.2 hpos_le, ← hkk']
        · have heq : (r.cfg i.castSucc).pos = k' + 1 := by omega
          have hk'lt : k' < w.length := by omega
          refine ⟨k' + 1, by omega, ?_⟩
          rw [htp_succ, ite_eq_left h1, htp', heq,
            frozenTape_update_succ w hk'lt]
      · omega
    · refine ⟨k, hkm, ?_⟩
      rw [htp_succ, ite_eq_right h1, htp]

/-- At the FIRST time a run reaches position `m + 1` (with `m ≤ |w|`), the tape is
`frozenTape w m` (cells `1..m` are all frozen, and cells `(m+1)..|w|` are untouched). -/
theorem Run.tape_eq_frozenTape_at_first_reach {M : ForgettingLA α Q} {w : List α} {T m : ℕ}
    (r : M.Run w T) (h0 : r.cfg 0 = M.initCfg w) (hm : m ≤ w.length)
    (t : Fin (T + 1)) (hpos : (r.cfg t).pos = m + 1)
    (hfirst : ∀ s : Fin (T + 1), s < t → (r.cfg s).pos ≤ m) :
    (r.cfg t).tape = frozenTape w m := by
  obtain ⟨k, hkm, htp⟩ := r.frontier_le_of_pos_le h0 t hfirst
  rcases r.hasFrontier h0 t with ⟨k', hk'w, htp', hpk'⟩ | ⟨hpos2, _⟩
  · have hEq : k = k' := frozenTape_inj (by omega) hk'w (htp.symm.trans htp')
    have hkm_eq : k = m := by omega
    simpa [hkm_eq] using htp
  · omega

/-- In any run, the head position changes by at most `1` per step, so if `r.cfg 0` has
`pos ≤ m + 1` and `r.cfg (Fin.last T)` has `pos ≥ m + 1`, there is a first time `t` with
`(r.cfg t).pos = m + 1` and `(r.cfg s).pos ≤ m` for all `s < t`. -/
theorem Run.exists_first_reach {M : ForgettingLA α Q} {w : List α} {T m : ℕ}
    (r : M.Run w T) (hstart : (r.cfg 0).pos ≤ m + 1) (hend : m + 1 ≤ (r.cfg (Fin.last T)).pos) :
    ∃ t : Fin (T + 1), (r.cfg t).pos = m + 1 ∧ ∀ s : Fin (T + 1), s < t → (r.cfg s).pos ≤ m := by
  classical
  have hex : ∃ n : ℕ, ∃ h : n ≤ T, m + 1 ≤ (r.cfg ⟨n, Nat.lt_succ_of_le h⟩).pos :=
    ⟨T, le_rfl, hend⟩
  let t₀ := Nat.find hex
  have ht₀_spec : ∃ h : t₀ ≤ T, m + 1 ≤ (r.cfg ⟨t₀, Nat.lt_succ_of_le h⟩).pos := Nat.find_spec hex
  obtain ⟨ht₀_le, ht₀_ge⟩ := ht₀_spec
  refine ⟨⟨t₀, Nat.lt_succ_of_le ht₀_le⟩, ?_, ?_⟩
  · by_cases h0 : t₀ = 0
    · have hle : (r.cfg ⟨t₀, Nat.lt_succ_of_le ht₀_le⟩).pos ≤ m + 1 := by
        simpa [h0] using hstart
      omega
    · have hprev_lt : t₀ - 1 < t₀ := by omega
      have hprev_le : t₀ - 1 ≤ T := by omega
      have hnot := Nat.find_min hex hprev_lt
      push Not at hnot
      have hprev_pos : (r.cfg ⟨t₀ - 1, Nat.lt_succ_of_le hprev_le⟩).pos ≤ m := by
        have := hnot hprev_le
        omega
      have hstep := r.step_valid ⟨t₀ - 1, by omega⟩
      obtain ⟨d, -, -, hmv, -⟩ := hstep
      have hcast : (⟨t₀ - 1, by omega⟩ : Fin T).castSucc =
          ⟨t₀ - 1, Nat.lt_succ_of_le hprev_le⟩ := rfl
      have hsucc : (⟨t₀ - 1, by omega⟩ : Fin T).succ =
          ⟨t₀, Nat.lt_succ_of_le ht₀_le⟩ := by
        ext; simp; omega
      rw [hcast, hsucc] at hmv
      cases d <;> simp only at hmv <;> omega
  · intro s hs
    have hslt : s.val < t₀ := hs
    have hnot := Nat.find_min hex hslt
    push Not at hnot
    have hlt := hnot (Nat.le_of_lt_succ s.isLt)
    have hseq : (⟨s.val, Nat.lt_succ_of_le (Nat.le_of_lt_succ s.isLt)⟩ : Fin (T + 1)) = s := rfl
    rw [hseq] at hlt
    omega

/-- Prefix transport: if a run on `u ++ v₁` stays at positions `≤ u.length` before time `T`,
then the same state/position trajectory is a valid run on `u ++ v₂` starting from `initCfg`,
reaching the same state and position `u.length + 1` with tape `frozenTape (u ++ v₂) u.length`. -/
theorem Run.transport_prefix {M : ForgettingLA α Q} {u v₁ v₂ : List α} {T : ℕ}
    (r : M.Run (u ++ v₁) T) (h0 : r.cfg 0 = M.initCfg (u ++ v₁))
    (hstay : ∀ s : Fin T, (r.cfg s.castSucc).pos ≤ u.length) :
    ∃ r' : M.Run (u ++ v₂) T,
      r'.cfg 0 = M.initCfg (u ++ v₂) ∧
      (∀ t : Fin (T + 1), (r'.cfg t).state = (r.cfg t).state ∧
        (r'.cfg t).pos = (r.cfg t).pos) := by
  classical
  have hfront : ∀ t : Fin (T + 1), ∃ k ≤ u.length, (r.cfg t).tape = frozenTape (u ++ v₁) k := by
    intro t
    apply r.frontier_le_of_pos_le h0 t
    intro s hs
    exact hstay ⟨s.val, by omega⟩
  choose kf hkf_le hkf_eq using hfront
  let cfg' : Fin (T + 1) → FConfig α Q :=
    fun t => ⟨(r.cfg t).state, (r.cfg t).pos, frozenTape (u ++ v₂) (kf t)⟩
  have hkf_le1 : ∀ t, kf t ≤ (u ++ v₁).length := fun t => by
    have := hkf_le t; rw [List.length_append]; omega
  have hzero_tape : frozenTape (u ++ v₂) (kf 0) = initTape (u ++ v₂) := by
    have h1 := hkf_eq 0
    rw [h0, initCfg, initTape_eq_frozenTape_zero] at h1
    have hkf0 : kf 0 = 0 := frozenTape_inj (hkf_le1 0) (Nat.zero_le _) h1.symm
    rw [hkf0, initTape_eq_frozenTape_zero]
  refine ⟨⟨cfg', ?_⟩, ?_, fun t => ⟨rfl, rfl⟩⟩
  · intro t
    obtain ⟨d, _, hδ, hmv, htp⟩ := r.step_valid t
    have hpos_le : (r.cfg t.castSucc).pos ≤ u.length := hstay t
    have hsym_eq :
        frozenTape (u ++ v₂) (kf t.castSucc) (r.cfg t.castSucc).pos =
        (r.cfg t.castSucc).tape (r.cfg t.castSucc).pos := by
      rw [hkf_eq t.castSucc]
      exact frozenTape_agree_of_prefix u v₂ v₁ hpos_le
    refine ⟨d, by simp [cfg']; omega, by simpa [cfg', hsym_eq] using hδ, hmv, ?_⟩
    simp only [cfg']
    have hupd_eq :
        (if 1 ≤ (r.cfg t.castSucc).pos ∧ (r.cfg t.castSucc).pos ≤ (u ++ v₂).length then
          Function.update (frozenTape (u ++ v₂) (kf t.castSucc)) (r.cfg t.castSucc).pos .forgot
        else frozenTape (u ++ v₂) (kf t.castSucc)) =
        frozenTape (u ++ v₂) (kf t.succ) := by
      have hlen1 : (r.cfg t.castSucc).pos ≤ (u ++ v₁).length := by simp; omega
      have hlen2 : (r.cfg t.castSucc).pos ≤ (u ++ v₂).length := by simp; omega
      by_cases h1 : 1 ≤ (r.cfg t.castSucc).pos
      · rw [ite_eq_left ⟨h1, hlen2⟩]
        rw [ite_eq_left ⟨h1, hlen1⟩,
          hkf_eq t.castSucc, hkf_eq t.succ] at htp
        by_cases hle_k : (r.cfg t.castSucc).pos ≤ kf t.castSucc
        · rw [frozenTape_update_of_le (u ++ v₁) h1 hlen1 hle_k] at htp
          rw [frozenTape_update_of_le (u ++ v₂) h1 hlen2 hle_k]
          have hkeq : kf t.succ = kf t.castSucc :=
            frozenTape_inj (hkf_le1 t.succ) (hkf_le1 t.castSucc) htp
          rw [hkeq]
        · have hhf := r.hasFrontier h0 t.castSucc
          have hpos_eq : (r.cfg t.castSucc).pos = kf t.castSucc + 1 := by
            rcases hhf with ⟨k', hk'w, htp', hpk'⟩ | ⟨hpos2, _⟩
            · have hkk' := frozenTape_inj (hkf_le1 t.castSucc) hk'w
                ((hkf_eq t.castSucc).symm.trans htp')
              omega
            · simp at hpos2; omega
          have hklt1 : kf t.castSucc < (u ++ v₁).length := by omega
          have hklt2 : kf t.castSucc < (u ++ v₂).length := by omega
          rw [hpos_eq, frozenTape_update_succ (u ++ v₁) hklt1] at htp
          rw [hpos_eq, frozenTape_update_succ (u ++ v₂) hklt2]
          have hkeq : kf t.succ = kf t.castSucc + 1 :=
            frozenTape_inj (hkf_le1 t.succ) (by omega) htp
          rw [hkeq]
      · rw [ite_eq_right (fun h => h1 h.1)]
        rw [ite_eq_right (fun h => h1 h.1), hkf_eq t.castSucc, hkf_eq t.succ] at htp
        have hkeq : kf t.succ = kf t.castSucc :=
          frozenTape_inj (hkf_le1 t.succ) (hkf_le1 t.castSucc) htp
        rw [hkeq]
    exact hupd_eq.symm
  · ext
    · simpa [cfg', initCfg] using congrArg FConfig.state h0
    · simpa [cfg', initCfg] using congrArg FConfig.pos h0
    · exact congrFun hzero_tape _

/-- Suffix transport: if `u₁.length = u₂.length`, any reachability between configurations
starting from `(q, u₁.length + 1, frozenTape (u₁ ++ v) u₁.length)` on `u₁ ++ v` is identical
to reachability on `u₂ ++ v`. -/
theorem reaches_transport_suffix {M : ForgettingLA α Q} {u₁ u₂ v : List α}
    (hlen : u₁.length = u₂.length) {c₁ c₂ : FConfig α Q}
    (h : M.Reaches (u₁ ++ v) c₁ c₂) : M.Reaches (u₂ ++ v) c₁ c₂ := by
  have hlen' : (u₁ ++ v).length = (u₂ ++ v).length := by simp [hlen]
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    refine .tail ih ?_
    obtain ⟨d, hp, hδ, hmv, htp⟩ := hstep
    exact ⟨d, by omega, hδ, hmv, by simpa [hlen'] using htp⟩

end ForgettingLA

/-- Read-only tape `▷ w ◁` of a two-way finite automaton on input `w`. -/
def twoWayTape {α : Type*} (w : List α) (i : ℕ) : TwoWaySym α :=
  if h0 : i = 0 then .lend
  else if hl : i ≤ w.length then .input (w[i - 1]'(by omega))
  else .rend

@[simp]
theorem twoWayTape_zero {α : Type*} (w : List α) : twoWayTape w 0 = .lend := by
  simp [twoWayTape]

theorem twoWayTape_of_le {α : Type*} (w : List α) {i : ℕ} (h1 : 1 ≤ i) (hl : i ≤ w.length) :
    twoWayTape w i = .input (w[i - 1]'(by omega)) := by
  have h0 : i ≠ 0 := by omega
  simp [twoWayTape, h0, hl]

theorem twoWayTape_rend {α : Type*} (w : List α) {i : ℕ} (hi : w.length < i) :
    twoWayTape w i = .rend := by
  have h0 : i ≠ 0 := by omega
  have hnot : ¬ i ≤ w.length := by omega
  simp [twoWayTape, h0, hnot]

/-- Configuration of a two-way finite automaton: finite-control state and head position. -/
@[ext]
structure TWConfig (Q : Type*) where
  /-- Current finite-control state. -/
  state : Q
  /-- Current head position (`0` for `▷`, `1..|w|` for input cells, `|w|+1` for `◁`,
  `|w|+2` for accepted past `◁`). -/
  pos : ℕ

/-- A two-way finite automaton (`2NFA` / `2DFA`) with end-markers `▷`, `◁` and acceptance by
passing the right end-marker in a final state (Section 2 of `arXiv:2307.16700`). -/
structure TwoWayFA (α : Type*) (Q : Type*) where
  /-- Transition relation mapping `(state, tapeSymbol)` to sets of `(nextState, direction)`. -/
  δ : Q → TwoWaySym α → Set (Q × Dir)
  /-- Initial state `q_I`. -/
  start : Q
  /-- Set of accepting states `F`. -/
  accept : Set Q

namespace TwoWayFA

variable {α : Type*} {Q : Type*}

/-- Initial configuration of `M`: state `M.start`, head on cell `1`. -/
def initCfg (M : TwoWayFA α Q) : TWConfig Q :=
  ⟨M.start, 1⟩

@[simp]
theorem initCfg_state (M : TwoWayFA α Q) : M.initCfg.state = M.start := by
  unfold initCfg; rfl

@[simp]
theorem initCfg_pos (M : TwoWayFA α Q) : M.initCfg.pos = 1 := by
  unfold initCfg; rfl

/-- Accepting configuration: head at `|w| + 2` (just past `◁`) in a final state. -/
def IsAccepting (M : TwoWayFA α Q) (w : List α) (c : TWConfig Q) : Prop :=
  c.pos = w.length + 2 ∧ c.state ∈ M.accept

theorem isAccepting_iff {M : TwoWayFA α Q} {w : List α} {c : TWConfig Q} :
    M.IsAccepting w c ↔ c.pos = w.length + 2 ∧ c.state ∈ M.accept := by
  unfold IsAccepting; rfl

/-- Single computation step of `M` on input `w` in direction `d`. -/
def StepDir (M : TwoWayFA α Q) (w : List α) (d : Dir) (c₁ c₂ : TWConfig Q) : Prop :=
  c₁.pos ≤ w.length + 1 ∧
  (c₂.state, d) ∈ M.δ c₁.state (twoWayTape w c₁.pos) ∧
  match d with
    | .left => 0 < c₁.pos ∧ c₂.pos = c₁.pos - 1
    | .right => c₂.pos = c₁.pos + 1

theorem stepDir_iff {M : TwoWayFA α Q} {w : List α} {d : Dir} {c₁ c₂ : TWConfig Q} :
    M.StepDir w d c₁ c₂ ↔
      c₁.pos ≤ w.length + 1 ∧
      (c₂.state, d) ∈ M.δ c₁.state (twoWayTape w c₁.pos) ∧
      match d with
        | .left => 0 < c₁.pos ∧ c₂.pos = c₁.pos - 1
        | .right => c₂.pos = c₁.pos + 1 := by
  unfold StepDir; rfl

/-- Single computation step of `M` on input `w`. -/
def Step (M : TwoWayFA α Q) (w : List α) (c₁ c₂ : TWConfig Q) : Prop :=
  ∃ d : Dir, M.StepDir w d c₁ c₂

theorem step_iff {M : TwoWayFA α Q} {w : List α} {c₁ c₂ : TWConfig Q} :
    M.Step w c₁ c₂ ↔ ∃ d : Dir, M.StepDir w d c₁ c₂ := by
  unfold Step; rfl

/-- Multi-step reachability of `M` on input `w`. -/
abbrev Reaches (M : TwoWayFA α Q) (w : List α) : TWConfig Q → TWConfig Q → Prop :=
  Relation.ReflTransGen (M.Step w)

/-- The language accepted by a two-way finite automaton `M`. -/
def accepts (M : TwoWayFA α Q) : Language α :=
  { w | ∃ c, M.Reaches w M.initCfg c ∧ M.IsAccepting w c }

theorem mem_accepts {M : TwoWayFA α Q} {w : List α} :
    w ∈ M.accepts ↔ ∃ c, M.Reaches w M.initCfg c ∧ M.IsAccepting w c := by
  unfold accepts; rfl

/-- Determinism (`2DFA`): every `(q, σ)` has at most one outgoing transition. -/
def IsDeterministic (M : TwoWayFA α Q) : Prop :=
  ∀ q s, (M.δ q s).Subsingleton

theorem isDeterministic_iff {M : TwoWayFA α Q} :
    M.IsDeterministic ↔ ∀ q s, (M.δ q s).Subsingleton := by
  unfold IsDeterministic; rfl

/-- A two-way automaton is *sweeping* if head direction can change only at the end-markers. -/
def IsSweeping (M : TwoWayFA α Q) : Prop :=
  ∀ w c₁ c₂ c₃ d₁ d₂,
    M.Reaches w M.initCfg c₁ →
    M.StepDir w d₁ c₁ c₂ →
    M.StepDir w d₂ c₂ c₃ →
    1 ≤ c₂.pos → c₂.pos ≤ w.length → d₁ = d₂

theorem isSweeping_iff {M : TwoWayFA α Q} :
    M.IsSweeping ↔
      ∀ w c₁ c₂ c₃ d₁ d₂,
        M.Reaches w M.initCfg c₁ →
        M.StepDir w d₁ c₁ c₂ →
        M.StepDir w d₂ c₂ c₃ →
        1 ≤ c₂.pos → c₂.pos ≤ w.length → d₁ = d₂ := by
  unfold IsSweeping; rfl

/-- `M` uses nondeterministic transitions only during the first sweep (after reaching `◁`,
every subsequent reachable configuration has at most one outgoing transition). -/
def NondetOnlyFirstSweep (M : TwoWayFA α Q) : Prop :=
  ∀ w c₁ c₂,
    M.Reaches w M.initCfg c₁ →
    c₁.pos = w.length + 1 →
    M.Reaches w c₁ c₂ →
    c₂.pos ≤ w.length + 1 →
    (M.δ c₂.state (twoWayTape w c₂.pos)).Subsingleton

theorem nondetOnlyFirstSweep_iff {M : TwoWayFA α Q} :
    M.NondetOnlyFirstSweep ↔
      ∀ w c₁ c₂,
        M.Reaches w M.initCfg c₁ →
        c₁.pos = w.length + 1 →
        M.Reaches w c₁ c₂ →
        c₂.pos ≤ w.length + 1 →
        (M.δ c₂.state (twoWayTape w c₂.pos)).Subsingleton := by
  unfold NondetOnlyFirstSweep; rfl

/-- Exact step determinism for a `2DFA`. -/
theorem step_deterministic {M : TwoWayFA α Q} (hdet : M.IsDeterministic) {w : List α}
    {c c₁ c₂ : TWConfig Q} (h1 : M.Step w c c₁) (h2 : M.Step w c c₂) : c₁ = c₂ := by
  obtain ⟨d₁, -, hδ₁, hmv₁⟩ := h1
  obtain ⟨d₂, -, hδ₂, hmv₂⟩ := h2
  have heq := hdet c.state (twoWayTape w c.pos) hδ₁ hδ₂
  have hst : c₁.state = c₂.state := congrArg Prod.fst heq
  have hd : d₁ = d₂ := congrArg Prod.snd heq
  subst hd
  have hpos : c₁.pos = c₂.pos := by
    cases d₁ <;> simp only at hmv₁ hmv₂ <;> omega
  exact TWConfig.ext hst hpos

end TwoWayFA

end Papers.arxiv_2307_16700
