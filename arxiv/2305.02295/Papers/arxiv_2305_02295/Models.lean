module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eli Gafni, Giuliano Losa, "Time is not a
   Healer, but it Sure Makes Hindsight 20:20", arXiv:2305.02295,
   https://arxiv.org/abs/2305.02295. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.OmegaSequence.Defs
public import CslibFrontier.Computability.Distributed.SharedMemory.Hierarchy
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Set.Image

import Mathlib.Tactic.Linarith

/-!
# Four 1-Resilient Distributed Models, Colorless Tasks, and Operational Simulations

Formalizes Section 2 (`sec:models`, `sec:simulations_and_tasks`) of Eli Gafni and Giuliano Losa,
*"Time is not a Healer, but it Sure Makes Hindsight 20:20"* (`arXiv:2305.02295`).

## Main definitions

- `ColorlessTask` and `consensusTask` (`main.tex:251-279`): colorless tasks as downward-closed
  relations between input and output sets (following Herlihy–Kozlov–Rajsbaum Ch. 4), and binary
  consensus (Agreement and Validity).
- `SyncAlg`, `ftsStep`, `ftsExec`, `ftrStep`, `ftrExec` (`main.tex:212-240`): the synchronous
  1-resilient fail-to-send (`FTS`) and 1-resilient fail-to-receive (`FTR`) models.
- `FlpAlg`, `FlpStep`, `FlpAdmissible` (`main.tex:203-208`): the asynchronous 1-resilient
  message-passing FLP model without self-communication.
- `SharedMemAlg`, `SharedMemStep`, `SharedMemAdmissible` (`main.tex:209-211`): the asynchronous
  1-resilient multi-writer multi-reader shared-memory model, reusing
  `Cslib.Distributed.SharedMemory.RegOp` and `Cslib.Distributed.SharedMemory.registerObj`.
- `DistModel`, `ModelAlg`, `ModelExec`, `Simulates`, `ModelEquiv`: unified four-model interface
  and operational simulation preorder `B ≤ A` (`Simulates P B A`).

## Main results

- `solvesColorlessTask_of_simulates` (`main.tex:267-269`, Lemma 2.1): if `A` operationally
  simulates `B`, then `A` solves every colorless task that `B` solves.
- `Simulates.refl`, `Simulates.trans`, `ModelEquiv.trans`: preorder and equivalence properties.
-/

namespace Papers.arxiv_2305_02295

public section

universe u v

/-! ### Common Process State and Write-Once Output Register -/

/-- Write-once output register update: preserves an existing output value and otherwise writes
the candidate value (`main.tex:195, 200`). -/
@[expose] def writeOnce {V : Type v} (cur cand : Option V) : Option V :=
  match cur with
  | some v => some v
  | none => cand

/-- Writing to a populated write-once register leaves its value unchanged. -/
@[simp] theorem writeOnce_some {V : Type v} (v : V) (cand : Option V) :
    writeOnce (some v) cand = some v := rfl

/-- Writing to an empty write-once register stores the candidate value. -/
@[simp] theorem writeOnce_none {V : Type v} (cand : Option V) :
    writeOnce none cand = cand := rfl

/-- Writing `none` to a write-once register leaves its current value unchanged. -/
@[simp] theorem writeOnce_right_none {V : Type v} (cur : Option V) :
    writeOnce cur none = cur := by
  cases cur <;> rfl

/-- Local state of a deterministic process: read-only input register, internal state, and
write-once output register (`main.tex:195`). -/
@[ext] structure ProcState (V : Type v) (S : Type*) where
  /-- Read-only input register. -/
  input : V
  /-- Mutable internal state. -/
  internal : S
  /-- Write-once output register (`none` when empty). -/
  out : Option V

/-- A system configuration maps each process to its local state (`main.tex:196`). -/
abbrev Config (P : Type u) (V : Type v) (S : Type*) : Type _ :=
  P → ProcState V S

/-! ### Colorless Tasks and Consensus -/

/-- A colorless task is a relation between sets of inputs received by processes and sets of outputs
produced by processes, closed under nonempty subsets of output sets (Herlihy et al., Ch. 4;
`main.tex:251-265`). -/
@[ext] structure ColorlessTask (V : Type v) where
  /-- Task specification relation `(I, O) ∈ Δ`. -/
  rel : Set V → Set V → Prop
  /-- Downward closure on nonempty output subsets (simplicial complex structure of output sets). -/
  downward_closed : ∀ {I O O' : Set V}, rel I O → O'.Nonempty → O' ⊆ O → rel I O'

/-- Binary consensus as a colorless task (`main.tex:272-279`):
- Agreement: no two processes output different values.
- Validity: if all processes receive the same input `b`, no process outputs `b' ≠ b`. -/
@[expose] def consensusTask : ColorlessTask Bool where
  rel I O :=
    (∀ a ∈ O, ∀ b ∈ O, a = b) ∧
    (∀ b : Bool, (∀ x ∈ I, x = b) → ∀ y ∈ O, y = b)
  downward_closed := fun ⟨hAgree, hValid⟩ _ hSub =>
    ⟨fun a ha b hb => hAgree a (hSub ha) b (hSub hb),
     fun b hI y hy => hValid b hI y (hSub hy)⟩

/-- Explicit Agreement and Validity characterization of `consensusTask` (`main.tex:272-279`). -/
theorem mem_consensusTask_iff {I O : Set Bool} :
    consensusTask.rel I O ↔
      (∀ a ∈ O, ∀ b ∈ O, a = b) ∧
      (∀ b : Bool, (∀ x ∈ I, x = b) → ∀ y ∈ O, y = b) := Iff.rfl

/-- For binary inputs, validity in `consensusTask` is equivalent to every output appearing as an
input (`O ⊆ I`). -/
theorem consensusTask_validity_iff_subset {I O : Set Bool} :
    (∀ b : Bool, (∀ x ∈ I, x = b) → ∀ y ∈ O, y = b) ↔ O ⊆ I := by
  constructor
  · intro hValid y hy
    by_contra hyI
    have hAll : ∀ x ∈ I, x = !y := by
      intro x hx
      cases x <;> cases y
      · exact absurd hx hyI
      · rfl
      · rfl
      · exact absurd hx hyI
    have hyEq := hValid (!y) hAll y hy
    cases y <;> contradiction
  · intro hSub b hAll y hy
    exact hAll y (hSub hy)

/-! ### Synchronous Round-by-Round Models: Fail-to-Send (`FTS`) and Fail-to-Receive (`FTR`) -/

/-- A deterministic synchronous round-by-round message-passing algorithm on process set `P` with
input/output type `V`, internal state type `S`, and message type `M` (`main.tex:212-240`).
A process never communicates with itself, so its received-message map has `none` at itself. -/
structure SyncAlg (P : Type u) (V : Type v) (S M : Type*) where
  /-- Initial internal state given process identifier and input value. -/
  init : P → V → S
  /-- Message broadcast at the start of a round from current read-only input and internal state. -/
  send : P → V → S → M
  /-- End-of-round internal state transition from local state and received messages. -/
  update : P → V → S → (P → Option M) → S
  /-- Optional end-of-round output value (written to the write-once output register if empty). -/
  output : P → V → S → (P → Option M) → Option V

/-- Initial configuration of a synchronous algorithm for input assignment `inp` (`main.tex:197`). -/
@[expose] def SyncAlg.initConfig {P : Type u} {V : Type v} {S M : Type*}
    (A : SyncAlg P V S M) (inp : P → V) : Config P V S :=
  fun p => ⟨inp p, A.init p (inp p), none⟩

/-- Input register of `SyncAlg.initConfig`. -/
@[simp] theorem SyncAlg.initConfig_input {P : Type u} {V : Type v} {S M : Type*}
    (A : SyncAlg P V S M) (inp : P → V) (p : P) : (A.initConfig inp p).input = inp p := rfl

/-- Internal state of `SyncAlg.initConfig`. -/
@[simp] theorem SyncAlg.initConfig_internal {P : Type u} {V : Type v} {S M : Type*}
    (A : SyncAlg P V S M) (inp : P → V) (p : P) :
    (A.initConfig inp p).internal = A.init p (inp p) := rfl

/-- Output register of `SyncAlg.initConfig`. -/
@[simp] theorem SyncAlg.initConfig_out {P : Type u} {V : Type v} {S M : Type*}
    (A : SyncAlg P V S M) (inp : P → V) (p : P) : (A.initConfig inp p).out = none := rfl

/-- Messages received by process `q` in one round of the 1-resilient fail-to-send model when the
adversary drops the message of `p` to processes in `drop` (`main.tex:201, 215, 219-220`). -/
@[expose] def SyncAlg.ftsRecv {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : SyncAlg P V S M) (p : P) (drop : Finset P) (c : Config P V S) (q s : P) : Option M :=
  if s = q ∨ (s = p ∧ q ∈ drop) then none
  else some (A.send s (c s).input (c s).internal)

/-- Processes never receive a message from themselves in `ftsRecv`. -/
@[simp] theorem SyncAlg.ftsRecv_self {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : SyncAlg P V S M) (p : P) (drop : Finset P) (c : Config P V S) (q : P) :
    A.ftsRecv p drop c q q = none := by
  simp [ftsRecv]

/-- Dropping `p`'s message to `q` yields `none` in `ftsRecv`. -/
theorem SyncAlg.ftsRecv_of_drop {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : SyncAlg P V S M) {p q : P} {drop : Finset P} (c : Config P V S) (hq : q ∈ drop) :
    A.ftsRecv p drop c q p = none := by
  simp [ftsRecv, hq]

/-- Delivering `s`'s message to `q` in `ftsRecv` when `s ≠ q` and `s`'s message is not dropped. -/
theorem SyncAlg.ftsRecv_of_ne_of_not_drop {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : SyncAlg P V S M) {p q s : P} {drop : Finset P} (c : Config P V S)
    (hsq : s ≠ q) (hnd : ¬ (s = p ∧ q ∈ drop)) :
    A.ftsRecv p drop c q s = some (A.send s (c s).input (c s).internal) := by
  simp [ftsRecv, hsq, hnd]

/-- Dropping no messages (`drop = ∅`) delivers all messages from other senders in `ftsRecv`. -/
theorem SyncAlg.ftsRecv_empty_drop {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : SyncAlg P V S M) (p : P) (c : Config P V S) {q s : P} (hsq : s ≠ q) :
    A.ftsRecv p ∅ c q s = some (A.send s (c s).input (c s).internal) :=
  A.ftsRecv_of_ne_of_not_drop c hsq (by simp)

/-- Silencing `p` (`drop = Finset.univ`) drops `p`'s message to every receiver in `ftsRecv`. -/
theorem SyncAlg.ftsRecv_univ_drop {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    [Fintype P] (A : SyncAlg P V S M) (p : P) (c : Config P V S) (q : P) :
    A.ftsRecv p Finset.univ c q p = none :=
  A.ftsRecv_of_drop c (Finset.mem_univ q)

/-- Characterization of when `ftsRecv` delivers no message. -/
theorem SyncAlg.ftsRecv_eq_none_iff {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : SyncAlg P V S M) (p : P) (drop : Finset P) (c : Config P V S) (q s : P) :
    A.ftsRecv p drop c q s = none ↔ s = q ∨ (s = p ∧ q ∈ drop) := by
  by_cases h : s = q ∨ (s = p ∧ q ∈ drop) <;> simp [ftsRecv, h]

/-- Characterization of when `ftsRecv` delivers a specific message `m`. -/
theorem SyncAlg.ftsRecv_eq_some_iff {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : SyncAlg P V S M) (p : P) (drop : Finset P) (c : Config P V S) (q s : P) (m : M) :
    A.ftsRecv p drop c q s = some m ↔
      s ≠ q ∧ ¬ (s = p ∧ q ∈ drop) ∧ A.send s (c s).input (c s).internal = m := by
  by_cases h : s = q ∨ (s = p ∧ q ∈ drop)
  · simp only [ftsRecv, h, ↓reduceIte, reduceCtorEq, false_iff]
    rintro ⟨hsq, hnd, _⟩
    exact h.elim hsq hnd
  · have hsq : s ≠ q := fun h1 => h (Or.inl h1)
    have hnd : ¬ (s = p ∧ q ∈ drop) := fun h2 => h (Or.inr h2)
    simp [ftsRecv, hsq, hnd]

/-- One deterministic synchronous round `c —(p, drop)→ c'` in the 1-resilient fail-to-send model
(`main.tex:219-221`). -/
@[expose] def SyncAlg.ftsStep {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : SyncAlg P V S M) (p : P) (drop : Finset P) (c : Config P V S) : Config P V S :=
  fun q =>
    let recv := A.ftsRecv p drop c q
    ⟨(c q).input,
     A.update q (c q).input (c q).internal recv,
     writeOnce (c q).out (A.output q (c q).input (c q).internal recv)⟩

/-- Internal state update of `ftsStep`. -/
theorem SyncAlg.ftsStep_internal {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : SyncAlg P V S M) (p : P) (drop : Finset P) (c : Config P V S) (q : P) :
    (A.ftsStep p drop c q).internal =
      A.update q (c q).input (c q).internal (A.ftsRecv p drop c q) := rfl

/-- Output register update of `ftsStep`. -/
theorem SyncAlg.ftsStep_out {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : SyncAlg P V S M) (p : P) (drop : Finset P) (c : Config P V S) (q : P) :
    (A.ftsStep p drop c q).out =
      writeOnce (c q).out (A.output q (c q).input (c q).internal (A.ftsRecv p drop c q)) := rfl

/-- Whether `p ∈ drop` is irrelevant in `ftsStep`, since a process never sends to itself
(`main.tex:220`). -/
theorem SyncAlg.ftsStep_insert_self {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : SyncAlg P V S M) (p : P) (drop : Finset P) (c : Config P V S) :
    A.ftsStep p (insert p drop) c = A.ftsStep p drop c := by
  funext q
  have hRecv : A.ftsRecv p (insert p drop) c q = A.ftsRecv p drop c q := by
    funext s
    simp only [SyncAlg.ftsRecv, Finset.mem_insert]
    by_cases hsq : s = q
    · simp [hsq]
    · by_cases hsp : s = p
      · subst hsp
        have hqp : q ≠ s := fun h => hsq h.symm
        simp [hqp]
      · simp [hsq, hsp]
  simp [SyncAlg.ftsStep, hRecv]

/-- Dropping no messages (`drop = ∅`) makes `ftsStep` independent of the chosen process `p`. -/
theorem SyncAlg.ftsStep_empty_eq {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : SyncAlg P V S M) (p₁ p₂ : P) (c : Config P V S) :
    A.ftsStep p₁ ∅ c = A.ftsStep p₂ ∅ c := by
  funext q
  have hRecv : A.ftsRecv p₁ ∅ c q = A.ftsRecv p₂ ∅ c q := by
    funext s
    simp [SyncAlg.ftsRecv]
  simp [SyncAlg.ftsStep, hRecv]

/-- Input registers are read-only across `ftsStep`. -/
@[simp] theorem SyncAlg.ftsStep_input {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : SyncAlg P V S M) (p : P) (drop : Finset P) (c : Config P V S) (q : P) :
    (A.ftsStep p drop c q).input = (c q).input := rfl

/-- Output registers are irrevocable (write-once) across `ftsStep`. -/
theorem SyncAlg.ftsStep_out_of_some {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : SyncAlg P V S M) (p : P) (drop : Finset P) (c : Config P V S) {q : P} {v : V}
    (h : (c q).out = some v) : (A.ftsStep p drop c q).out = some v := by
  simp [SyncAlg.ftsStep, h]

/-- Adversary schedule for the 1-resilient fail-to-send model: each round selects a sender `p`
and a set of receivers `drop` (`main.tex:223-227`). -/
abbrev FtsAdv (P : Type u) : Type u := ℕ → P × Finset P

/-- Infinite fail-to-send execution starting from an arbitrary configuration `c`. -/
@[expose] def SyncAlg.ftsExecFrom {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : SyncAlg P V S M) (c : Config P V S) (adv : FtsAdv P) :
    Cslib.ωSequence (Config P V S) :=
  ⟨Nat.rec c (fun r cur => A.ftsStep (adv r).1 (adv r).2 cur)⟩

/-- Base round of `ftsExecFrom`. -/
@[simp] theorem SyncAlg.ftsExecFrom_zero {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : SyncAlg P V S M) (c : Config P V S) (adv : FtsAdv P) :
    A.ftsExecFrom c adv 0 = c := rfl

/-- Step equation of `ftsExecFrom`. -/
@[simp] theorem SyncAlg.ftsExecFrom_succ {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : SyncAlg P V S M) (c : Config P V S) (adv : FtsAdv P) (r : ℕ) :
    A.ftsExecFrom c adv (r + 1) = A.ftsStep (adv r).1 (adv r).2 (A.ftsExecFrom c adv r) := rfl

/-- Shift invariance of `ftsExecFrom`: continuing from round `k` matches shifting the adversary. -/
theorem SyncAlg.ftsExecFrom_add {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : SyncAlg P V S M) (c : Config P V S) (adv : FtsAdv P) (k r : ℕ) :
    A.ftsExecFrom c adv (k + r) =
      A.ftsExecFrom (A.ftsExecFrom c adv k) (fun i => adv (k + i)) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [← Nat.add_assoc, ftsExecFrom_succ, ftsExecFrom_succ, ih]

/-- Output monotonicity along `ftsExecFrom`. -/
theorem SyncAlg.ftsExecFrom_out_mono {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : SyncAlg P V S M) (c : Config P V S) (adv : FtsAdv P) {q : P} {v : V} {r₁ r₂ : ℕ}
    (hr : r₁ ≤ r₂) (h : (A.ftsExecFrom c adv r₁ q).out = some v) :
    (A.ftsExecFrom c adv r₂ q).out = some v := by
  induction hr with
  | refl => exact h
  | step _ ih => exact A.ftsStep_out_of_some _ _ _ ih

/-- Infinite fail-to-send execution from the initial configuration for `inp`
(`main.tex:223-227`). -/
@[expose] def SyncAlg.ftsExec {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : SyncAlg P V S M) (inp : P → V) (adv : FtsAdv P) :
    Cslib.ωSequence (Config P V S) :=
  A.ftsExecFrom (A.initConfig inp) adv

/-- Base round of `ftsExec`. -/
@[simp] theorem SyncAlg.ftsExec_zero {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : SyncAlg P V S M) (inp : P → V) (adv : FtsAdv P) :
    A.ftsExec inp adv 0 = A.initConfig inp := rfl

/-- Step equation of `ftsExec`. -/
@[simp] theorem SyncAlg.ftsExec_succ {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : SyncAlg P V S M) (inp : P → V) (adv : FtsAdv P) (r : ℕ) :
    A.ftsExec inp adv (r + 1) = A.ftsStep (adv r).1 (adv r).2 (A.ftsExec inp adv r) := rfl

/-- Shift invariance of `ftsExec` via `ftsExecFrom`. -/
theorem SyncAlg.ftsExec_add {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : SyncAlg P V S M) (inp : P → V) (adv : FtsAdv P) (k r : ℕ) :
    A.ftsExec inp adv (k + r) =
      A.ftsExecFrom (A.ftsExec inp adv k) (fun i => adv (k + i)) r :=
  A.ftsExecFrom_add (A.initConfig inp) adv k r

/-- Messages received by process `q` in one round of the 1-resilient fail-to-receive model when
each process `q` misses at most the single sender `miss q` (`main.tex:237-240`). -/
@[expose] def SyncAlg.ftrRecv {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : SyncAlg P V S M) (miss : P → Option P) (c : Config P V S) (q s : P) : Option M :=
  if s = q ∨ miss q = some s then none
  else some (A.send s (c s).input (c s).internal)

/-- Processes never receive a message from themselves in `ftrRecv`. -/
@[simp] theorem SyncAlg.ftrRecv_self {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : SyncAlg P V S M) (miss : P → Option P) (c : Config P V S) (q : P) :
    A.ftrRecv miss c q q = none := by
  simp [ftrRecv]

/-- Omitting `s` at receiver `q` yields `none` in `ftrRecv`. -/
theorem SyncAlg.ftrRecv_of_miss {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : SyncAlg P V S M) {miss : P → Option P} (c : Config P V S) {q s : P}
    (hm : miss q = some s) : A.ftrRecv miss c q s = none := by
  simp [ftrRecv, hm]

/-- Delivering `s`'s message to `q` in `ftrRecv` when `s ≠ q` and `miss q ≠ some s`. -/
theorem SyncAlg.ftrRecv_of_ne_of_ne_miss {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : SyncAlg P V S M) {miss : P → Option P} (c : Config P V S) {q s : P}
    (hsq : s ≠ q) (hnm : miss q ≠ some s) :
    A.ftrRecv miss c q s = some (A.send s (c s).input (c s).internal) := by
  simp [ftrRecv, hsq, hnm]

/-- Characterization of when `ftrRecv` delivers no message. -/
theorem SyncAlg.ftrRecv_eq_none_iff {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : SyncAlg P V S M) (miss : P → Option P) (c : Config P V S) (q s : P) :
    A.ftrRecv miss c q s = none ↔ s = q ∨ miss q = some s := by
  by_cases h : s = q ∨ miss q = some s <;> simp [ftrRecv, h]

/-- Characterization of when `ftrRecv` delivers a specific message `m`. -/
theorem SyncAlg.ftrRecv_eq_some_iff {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : SyncAlg P V S M) (miss : P → Option P) (c : Config P V S) (q s : P) (m : M) :
    A.ftrRecv miss c q s = some m ↔
      s ≠ q ∧ miss q ≠ some s ∧ A.send s (c s).input (c s).internal = m := by
  by_cases h : s = q ∨ miss q = some s
  · simp only [ftrRecv, h, ↓reduceIte, reduceCtorEq, false_iff]
    rintro ⟨hsq, hnm, _⟩
    exact h.elim hsq hnm
  · push Not at h
    simp [ftrRecv, h.1, h.2]

/-- One deterministic synchronous round in the 1-resilient fail-to-receive model
(`main.tex:237-240`). -/
@[expose] def SyncAlg.ftrStep {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : SyncAlg P V S M) (miss : P → Option P) (c : Config P V S) : Config P V S :=
  fun q =>
    let recv := A.ftrRecv miss c q
    ⟨(c q).input,
     A.update q (c q).input (c q).internal recv,
     writeOnce (c q).out (A.output q (c q).input (c q).internal recv)⟩

/-- Internal state update of `ftrStep`. -/
theorem SyncAlg.ftrStep_internal {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : SyncAlg P V S M) (miss : P → Option P) (c : Config P V S) (q : P) :
    (A.ftrStep miss c q).internal =
      A.update q (c q).input (c q).internal (A.ftrRecv miss c q) := rfl

/-- Output register update of `ftrStep`. -/
theorem SyncAlg.ftrStep_out {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : SyncAlg P V S M) (miss : P → Option P) (c : Config P V S) (q : P) :
    (A.ftrStep miss c q).out =
      writeOnce (c q).out (A.output q (c q).input (c q).internal (A.ftrRecv miss c q)) := rfl

/-- Input registers are read-only across `ftrStep`. -/
@[simp] theorem SyncAlg.ftrStep_input {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : SyncAlg P V S M) (miss : P → Option P) (c : Config P V S) (q : P) :
    (A.ftrStep miss c q).input = (c q).input := rfl

/-- Output registers are irrevocable (write-once) across `ftrStep`. -/
theorem SyncAlg.ftrStep_out_of_some {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : SyncAlg P V S M) (miss : P → Option P) (c : Config P V S) {q : P} {v : V}
    (h : (c q).out = some v) : (A.ftrStep miss c q).out = some v := by
  simp [SyncAlg.ftrStep, h]

/-- Adversary schedule for the 1-resilient fail-to-receive model: in each round `r`, each receiver
`q` misses at most the single sender `adv r q` (`main.tex:237-240`). -/
abbrev FtrAdv (P : Type u) : Type u := ℕ → P → Option P

/-- Infinite fail-to-receive execution starting from an arbitrary configuration `c`. -/
@[expose] def SyncAlg.ftrExecFrom {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : SyncAlg P V S M) (c : Config P V S) (adv : FtrAdv P) :
    Cslib.ωSequence (Config P V S) :=
  ⟨Nat.rec c (fun r cur => A.ftrStep (adv r) cur)⟩

/-- Base round of `ftrExecFrom`. -/
@[simp] theorem SyncAlg.ftrExecFrom_zero {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : SyncAlg P V S M) (c : Config P V S) (adv : FtrAdv P) :
    A.ftrExecFrom c adv 0 = c := rfl

/-- Step equation of `ftrExecFrom`. -/
@[simp] theorem SyncAlg.ftrExecFrom_succ {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : SyncAlg P V S M) (c : Config P V S) (adv : FtrAdv P) (r : ℕ) :
    A.ftrExecFrom c adv (r + 1) = A.ftrStep (adv r) (A.ftrExecFrom c adv r) := rfl

/-- Output monotonicity along `ftrExecFrom`. -/
theorem SyncAlg.ftrExecFrom_out_mono {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : SyncAlg P V S M) (c : Config P V S) (adv : FtrAdv P) {q : P} {v : V} {r₁ r₂ : ℕ}
    (hr : r₁ ≤ r₂) (h : (A.ftrExecFrom c adv r₁ q).out = some v) :
    (A.ftrExecFrom c adv r₂ q).out = some v := by
  induction hr with
  | refl => exact h
  | step _ ih => exact A.ftrStep_out_of_some _ _ ih

/-- Infinite fail-to-receive execution from the initial configuration for `inp`. -/
@[expose] def SyncAlg.ftrExec {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : SyncAlg P V S M) (inp : P → V) (adv : FtrAdv P) :
    Cslib.ωSequence (Config P V S) :=
  A.ftrExecFrom (A.initConfig inp) adv

/-- Base round of `ftrExec`. -/
@[simp] theorem SyncAlg.ftrExec_zero {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : SyncAlg P V S M) (inp : P → V) (adv : FtrAdv P) :
    A.ftrExec inp adv 0 = A.initConfig inp := rfl

/-- Step equation of `ftrExec`. -/
@[simp] theorem SyncAlg.ftrExec_succ {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : SyncAlg P V S M) (inp : P → V) (adv : FtrAdv P) (r : ℕ) :
    A.ftrExec inp adv (r + 1) = A.ftrStep (adv r) (A.ftrExec inp adv r) := rfl

/-- Every fail-to-send round is a special case of a fail-to-receive round (`main.tex:290`). -/
theorem SyncAlg.ftsStep_eq_ftrStep {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : SyncAlg P V S M) (p : P) (drop : Finset P) (c : Config P V S) :
    A.ftsStep p drop c = A.ftrStep (fun q => if q ∈ drop then some p else none) c := by
  funext q
  have hRecv : A.ftsRecv p drop c q =
      A.ftrRecv (fun q => if q ∈ drop then some p else none) c q := by
    funext s
    simp only [SyncAlg.ftsRecv, SyncAlg.ftrRecv]
    by_cases hq : q ∈ drop <;> simp [hq, eq_comm]
  simp [SyncAlg.ftsStep, SyncAlg.ftrStep, hRecv]

/-! ### The Asynchronous 1-Resilient FLP Model -/

/-- A point-to-point message in the FLP model carrying sender, destination, and payload. -/
@[ext] structure FlpMsg (P : Type u) (M : Type*) where
  /-- Sender process. -/
  src : P
  /-- Destination process. -/
  dest : P
  /-- Message payload. -/
  body : M

/-- Outcome of one atomic step of a process in the FLP model (`main.tex:204`):
updated internal state, optional write-once output, and finite list of outgoing messages. -/
@[ext] structure FlpStepResult (P : Type u) (V : Type v) (S M : Type*) where
  /-- Next internal state. -/
  nextInternal : S
  /-- Optional output value. -/
  nextOut : Option V
  /-- Outgoing `(destination, payload)` pairs (self-addressed pairs are filtered out). -/
  outgoing : List (P × M)

/-- A deterministic asynchronous message-passing algorithm in the FLP model (`main.tex:203-208`). -/
structure FlpAlg (P : Type u) (V : Type v) (S M : Type*) where
  /-- Initial internal state from process identifier and input value. -/
  init : P → V → S
  /-- Atomic step: optionally receive a message, update state/output, and send messages. -/
  step : P → V → S → Option (FlpMsg P M) → FlpStepResult P V S M

/-- Global configuration of the FLP model: per-process local states and in-flight message pool. -/
@[ext] structure FlpConfig (P : Type u) (V : Type v) (S M : Type*) where
  /-- Local state of each process. -/
  proc : Config P V S
  /-- Multiset of in-flight messages. -/
  pool : Multiset (FlpMsg P M)

/-- Action in an FLP execution: stepping process and optional delivered message. -/
abbrev FlpAction (P : Type u) (M : Type*) : Type _ := P × Option (FlpMsg P M)

/-- Initial FLP configuration for input assignment `inp`: empty message pool, initial states,
empty output registers (`main.tex:197`). -/
@[expose] def FlpAlg.initConfig {P : Type u} {V : Type v} {S M : Type*}
    (A : FlpAlg P V S M) (inp : P → V) : FlpConfig P V S M :=
  ⟨fun p => ⟨inp p, A.init p (inp p), none⟩, 0⟩

/-- Input register in `FlpAlg.initConfig`. -/
@[simp] theorem FlpAlg.initConfig_proc_input {P : Type u} {V : Type v} {S M : Type*}
    (A : FlpAlg P V S M) (inp : P → V) (p : P) :
    ((A.initConfig inp).proc p).input = inp p := rfl

/-- Internal state in `FlpAlg.initConfig`. -/
@[simp] theorem FlpAlg.initConfig_proc_internal {P : Type u} {V : Type v} {S M : Type*}
    (A : FlpAlg P V S M) (inp : P → V) (p : P) :
    ((A.initConfig inp).proc p).internal = A.init p (inp p) := rfl

/-- Output register in `FlpAlg.initConfig`. -/
@[simp] theorem FlpAlg.initConfig_proc_out {P : Type u} {V : Type v} {S M : Type*}
    (A : FlpAlg P V S M) (inp : P → V) (p : P) :
    ((A.initConfig inp).proc p).out = none := rfl

/-- Initial FLP message pool is empty. -/
@[simp] theorem FlpAlg.initConfig_pool {P : Type u} {V : Type v} {S M : Type*}
    (A : FlpAlg P V S M) (inp : P → V) :
    (A.initConfig inp).pool = 0 := rfl

/-- Multiset of outgoing messages produced by process `p`, excluding self-messages
(`main.tex:201`). -/
@[expose] def flpOutMsgs {P : Type u} {M : Type*} [DecidableEq P]
    (p : P) (outgoing : List (P × M)) : Multiset (FlpMsg P M) :=
  Multiset.ofList
    ((outgoing.filter (fun pm => decide (pm.1 ≠ p))).map (fun pm => ⟨p, pm.1, pm.2⟩))

/-- Empty outgoing list produces no messages. -/
@[simp] theorem flpOutMsgs_nil {P : Type u} {M : Type*} [DecidableEq P] (p : P) :
    flpOutMsgs p ([] : List (P × M)) = 0 := rfl

/-- Step equation of `flpOutMsgs` on `List.cons`. -/
theorem flpOutMsgs_cons {P : Type u} {M : Type*} [DecidableEq P]
    (p : P) (pm : P × M) (l : List (P × M)) :
    flpOutMsgs p (pm :: l) =
      if pm.1 ≠ p then ⟨p, pm.1, pm.2⟩ ::ₘ flpOutMsgs p l else flpOutMsgs p l := by
  by_cases h : pm.1 ≠ p <;> simp [flpOutMsgs, h]

/-- Membership characterization for `flpOutMsgs`. -/
theorem mem_flpOutMsgs_iff {P : Type u} {M : Type*} [DecidableEq P]
    {p : P} {outgoing : List (P × M)} {m : FlpMsg P M} :
    m ∈ flpOutMsgs p outgoing ↔ m.src = p ∧ m.dest ≠ p ∧ (m.dest, m.body) ∈ outgoing := by
  simp only [flpOutMsgs, Multiset.mem_coe, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨d, b⟩, ⟨hm, hne⟩, rfl⟩
    exact ⟨rfl, hne, hm⟩
  · rintro ⟨hsrc, hne, hm⟩
    exact ⟨(m.dest, m.body), ⟨hm, hne⟩, by cases m; cases hsrc; rfl⟩

/-- `flpOutMsgs` distributes over `List.append`. -/
theorem flpOutMsgs_append {P : Type u} {M : Type*} [DecidableEq P]
    (p : P) (l₁ l₂ : List (P × M)) :
    flpOutMsgs p (l₁ ++ l₂) = flpOutMsgs p l₁ + flpOutMsgs p l₂ := by
  simp [flpOutMsgs, List.filter_append, List.map_append]

/-- `flpOutMsgs` on a list of `(dest, body)` pairs with `dest ≠ p` equals mapping directly. -/
theorem flpOutMsgs_eq_map_of_forall_ne {P : Type u} {M : Type*} [DecidableEq P]
    (p : P) (outgoing : List (P × M)) (h : ∀ pm ∈ outgoing, pm.1 ≠ p) :
    flpOutMsgs p outgoing = Multiset.ofList (outgoing.map fun pm => ⟨p, pm.1, pm.2⟩) := by
  have hFilt : outgoing.filter (fun pm => decide (pm.1 ≠ p)) = outgoing :=
    List.filter_eq_self.mpr fun pm hpm => decide_eq_true (h pm hpm)
  unfold flpOutMsgs
  rw [hFilt]

/-- Every message in `flpOutMsgs p outgoing` has `src = p` and `dest ≠ p`. -/
theorem mem_flpOutMsgs_src_ne_dest {P : Type u} {M : Type*} [DecidableEq P]
    {p : P} {outgoing : List (P × M)} {m : FlpMsg P M}
    (hm : m ∈ flpOutMsgs p outgoing) : m.src = p ∧ m.dest ≠ p :=
  let ⟨h1, h2, _⟩ := mem_flpOutMsgs_iff.mp hm; ⟨h1, h2⟩

/-- Single atomic transition relation in the FLP model (`main.tex:204`). -/
@[expose] def FlpAlg.Step {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : FlpAlg P V S M) (act : FlpAction P M) (c c' : FlpConfig P V S M) : Prop :=
  let p := act.1
  let recv := act.2
  let res := A.step p (c.proc p).input (c.proc p).internal recv
  c'.proc = Function.update c.proc p
    ⟨(c.proc p).input, res.nextInternal, writeOnce (c.proc p).out res.nextOut⟩ ∧
  match recv with
  | none => c'.pool = c.pool + flpOutMsgs p res.outgoing
  | some m => m.dest = p ∧ ∃ rest, c.pool = m ::ₘ rest ∧ c'.pool = rest + flpOutMsgs p res.outgoing

/-- Input registers are invariant under `FlpAlg.Step`. -/
theorem FlpAlg.Step.input_eq {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    {A : FlpAlg P V S M} {act : FlpAction P M} {c c' : FlpConfig P V S M}
    (h : A.Step act c c') (q : P) : (c'.proc q).input = (c.proc q).input := by
  rcases h with ⟨hproc, _⟩
  rw [hproc]
  by_cases hq : q = act.1
  · subst hq; simp
  · simp [hq]

/-- Output registers are irrevocable under `FlpAlg.Step`. -/
theorem FlpAlg.Step.out_of_some {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    {A : FlpAlg P V S M} {act : FlpAction P M} {c c' : FlpConfig P V S M}
    (h : A.Step act c c') {q : P} {v : V} (hout : (c.proc q).out = some v) :
    (c'.proc q).out = some v := by
  rcases h with ⟨hproc, _⟩
  rw [hproc]
  by_cases hq : q = act.1
  · subst hq; simp [hout]
  · simp [hq, hout]

/-- Processes other than the stepping process keep their local state unchanged. -/
theorem FlpAlg.Step.proc_of_ne {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    {A : FlpAlg P V S M} {act : FlpAction P M} {c c' : FlpConfig P V S M}
    (h : A.Step act c c') {q : P} (hq : q ≠ act.1) : c'.proc q = c.proc q := by
  rcases h with ⟨hproc, _⟩
  rw [hproc, Function.update_of_ne hq]

/-- A process is non-faulty (live) in an FLP execution if it takes infinitely many steps
(`main.tex:207`). -/
@[expose] def FlpLive {P : Type u} {M : Type*} (p : P)
    (acts : Cslib.ωSequence (FlpAction P M)) : Prop :=
  ∀ k : ℕ, ∃ j, k ≤ j ∧ (acts j).1 = p

/-- Admissible infinite execution of an FLP algorithm (`main.tex:206-207`):
starts from `initConfig`, follows `Step`, has at most one fail-stop process (not `FlpLive`),
and eventually delivers every message addressed to every non-faulty process. -/
structure FlpAdmissible {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : FlpAlg P V S M) (inp : P → V)
    (cs : Cslib.ωSequence (FlpConfig P V S M))
    (acts : Cslib.ωSequence (FlpAction P M)) : Prop where
  /-- Starts from the initial configuration for `inp`. -/
  init : cs 0 = A.initConfig inp
  /-- Each consecutive pair of configurations is a valid atomic FLP step. -/
  step : ∀ k, A.Step (acts k) (cs k) (cs (k + 1))
  /-- At most one process fail-stops. -/
  atMostOneCrash : ∀ p q, ¬ FlpLive p acts → ¬ FlpLive q acts → p = q
  /-- Every message addressed to a non-faulty process is eventually delivered. -/
  fairDelivery : ∀ p, FlpLive p acts → ∀ m k, m.dest = p → m ∈ (cs k).pool →
    ∃ j, k ≤ j ∧ acts j = (p, some m)

/-- Output monotonicity along an admissible FLP execution. -/
theorem FlpAdmissible.out_mono {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    {A : FlpAlg P V S M} {inp : P → V} {cs : Cslib.ωSequence (FlpConfig P V S M)}
    {acts : Cslib.ωSequence (FlpAction P M)} (ha : FlpAdmissible A inp cs acts)
    {q : P} {v : V} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (hout : ((cs k₁).proc q).out = some v) :
    ((cs k₂).proc q).out = some v := by
  induction hk with
  | refl => exact hout
  | step _ ih => exact (ha.step _).out_of_some ih

/-! ### The Asynchronous 1-Resilient Shared-Memory Model -/

/-- A deterministic asynchronous multi-writer multi-reader shared-memory algorithm
(`main.tex:209-211`), reusing `Cslib.Distributed.SharedMemory.RegOp` for atomic register reads
and writes. -/
structure SharedMemAlg (P : Type u) (V : Type v) (I RegVal S : Type*) where
  /-- Initial value of each shared register. -/
  initReg : I → RegVal
  /-- Initial internal state of each process given its input. -/
  init : P → V → S
  /-- Target register accessed in the next atomic step. -/
  target : P → V → S → I
  /-- Register operation (read or write) invoked on the target register. -/
  op : P → V → S → Cslib.Distributed.SharedMemory.RegOp RegVal
  /-- Next internal state given the register response (`some val` for read, `none` for write). -/
  next : P → V → S → Option RegVal → S
  /-- Optional write-once output value after the step. -/
  output : P → V → S → Option RegVal → Option V

/-- Global configuration of the 1-resilient shared-memory model. -/
@[ext] structure SharedMemConfig (P : Type u) (V : Type v) (I RegVal S : Type*) where
  /-- Current value of every MWMR register. -/
  mem : I → RegVal
  /-- Local state of each process. -/
  proc : Config P V S

/-- Initial shared-memory configuration for input assignment `inp`. -/
@[expose] def SharedMemAlg.initConfig {P : Type u} {V : Type v} {I RegVal S : Type*}
    (A : SharedMemAlg P V I RegVal S) (inp : P → V) : SharedMemConfig P V I RegVal S :=
  ⟨A.initReg, fun p => ⟨inp p, A.init p (inp p), none⟩⟩

/-- Atomic transition relation in the 1-resilient shared-memory model, invoking
`Cslib.Distributed.SharedMemory.registerObj`. -/
@[expose] def SharedMemAlg.Step {P : Type u} {V : Type v} {I RegVal S : Type*} [DecidableEq P]
    (A : SharedMemAlg P V I RegVal S) (p : P) (c c' : SharedMemConfig P V I RegVal S) : Prop :=
  let st := c.proc p
  let r := A.target p st.input st.internal
  let res := (Cslib.Distributed.SharedMemory.registerObj (A.initReg r)).step
    (A.op p st.input st.internal) (c.mem r)
  c'.mem r = res.1 ∧
  (∀ j, j ≠ r → c'.mem j = c.mem j) ∧
  c'.proc = Function.update c.proc p
    ⟨st.input, A.next p st.input st.internal res.2,
     writeOnce st.out (A.output p st.input st.internal res.2)⟩

/-- A process is non-faulty (live) in a shared-memory execution if it takes infinitely many
steps. -/
@[expose] def SmLive {P : Type u} (p : P) (sched : Cslib.ωSequence P) : Prop :=
  ∀ k : ℕ, ∃ j, k ≤ j ∧ sched j = p

/-- Admissible infinite execution of a 1-resilient shared-memory algorithm (`main.tex:209-211`). -/
structure SharedMemAdmissible {P : Type u} {V : Type v} {I RegVal S : Type*} [DecidableEq P]
    (A : SharedMemAlg P V I RegVal S) (inp : P → V)
    (cs : Cslib.ωSequence (SharedMemConfig P V I RegVal S))
    (sched : Cslib.ωSequence P) : Prop where
  /-- Starts from the initial configuration for `inp`. -/
  init : cs 0 = A.initConfig inp
  /-- Every transition executes an atomic register operation of the scheduled process. -/
  step : ∀ k, A.Step (sched k) (cs k) (cs (k + 1))
  /-- At most one process fail-stops. -/
  atMostOneCrash : ∀ p q, ¬ SmLive p sched → ¬ SmLive q sched → p = q

/-! ### Unified Four-Model Interface, Colorless Task Solvability, and Operational Simulation -/

/-- The four 1-resilient distributed computing models studied in `main.tex:134-141, 191-240`. -/
inductive DistModel where
  /-- Asynchronous message-passing model with at most one fail-stop process. -/
  | flp
  /-- Asynchronous MWMR shared-memory model with at most one fail-stop process. -/
  | sharedMem
  /-- Synchronous round-by-round 1-resilient fail-to-receive model. -/
  | ftr
  /-- Synchronous round-by-round 1-resilient fail-to-send model. -/
  | fts
  deriving DecidableEq, Repr

/-- Algorithms in each of the four distributed models on process set `P` and task value type `V`. -/
@[expose] def ModelAlg (P : Type u) (V : Type v) : DistModel → Type (max u v + 1)
  | .flp => Σ (S M : Type (max u v)), FlpAlg P V S M
  | .sharedMem => Σ (I RegVal S : Type (max u v)), SharedMemAlg P V I RegVal S
  | .ftr => Σ (S M : Type (max u v)), SyncAlg P V S M
  | .fts => Σ (S M : Type (max u v)), SyncAlg P V S M

/-- Bundled admissible execution of an FLP algorithm. -/
structure FlpExec {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : FlpAlg P V S M) (inp : P → V) where
  /-- Sequence of global configurations. -/
  cs : Cslib.ωSequence (FlpConfig P V S M)
  /-- Sequence of atomic actions. -/
  acts : Cslib.ωSequence (FlpAction P M)
  /-- Admissibility proof. -/
  admissible : FlpAdmissible A inp cs acts

/-- Bundled admissible execution of a 1-resilient shared-memory algorithm. -/
structure SharedMemExec {P : Type u} {V : Type v} {I RegVal S : Type*} [DecidableEq P]
    (A : SharedMemAlg P V I RegVal S) (inp : P → V) where
  /-- Sequence of global configurations. -/
  cs : Cslib.ωSequence (SharedMemConfig P V I RegVal S)
  /-- Sequence of scheduled processes. -/
  sched : Cslib.ωSequence P
  /-- Admissibility proof. -/
  admissible : SharedMemAdmissible A inp cs sched

/-- Admissible executions of a model algorithm `alg` on input assignment `inp`. -/
@[expose] def ModelExec {P : Type u} {V : Type v} [DecidableEq P] :
    {m : DistModel} → ModelAlg P V m → (P → V) → Type (max u v)
  | .flp, ⟨_, _, A⟩, inp => FlpExec A inp
  | .sharedMem, ⟨_, _, _, A⟩, inp => SharedMemExec A inp
  | .ftr, _, _ => ULift.{v} (FtrAdv P)
  | .fts, _, _ => ULift.{v} (FtsAdv P)

/-- Set of all output values produced by any process in an execution (`main.tex:258`). -/
@[expose] def ModelExec.outputs {P : Type u} {V : Type v} [DecidableEq P] :
    {m : DistModel} → {alg : ModelAlg P V m} → {inp : P → V} → ModelExec alg inp → Set V
  | .flp, _, _, e => {v | ∃ k p, ((e.cs k).proc p).out = some v}
  | .sharedMem, _, _, e => {v | ∃ k p, ((e.cs k).proc p).out = some v}
  | .ftr, ⟨_, _, A⟩, inp, adv => {v | ∃ r p, (A.ftrExec inp adv.down r p).out = some v}
  | .fts, ⟨_, _, A⟩, inp, adv => {v | ∃ r p, (A.ftsExec inp adv.down r p).out = some v}

/-- Termination condition in a single execution: every non-faulty process eventually produces an
output (`main.tex:257`). -/
@[expose] def ModelExec.allLiveOutput {P : Type u} {V : Type v} [DecidableEq P] :
    {m : DistModel} → {alg : ModelAlg P V m} → {inp : P → V} → ModelExec alg inp → Prop
  | .flp, _, _, e => ∀ p, FlpLive p e.acts → ∃ k v, ((e.cs k).proc p).out = some v
  | .sharedMem, _, _, e => ∀ p, SmLive p e.sched → ∃ k v, ((e.cs k).proc p).out = some v
  | .ftr, ⟨_, _, A⟩, inp, adv => ∀ p, ∃ r v, (A.ftrExec inp adv.down r p).out = some v
  | .fts, ⟨_, _, A⟩, inp, adv => ∀ p, ∃ r v, (A.ftsExec inp adv.down r p).out = some v

/-- When `2 ≤ Fintype.card P`, every admissible execution in which all non-faulty processes output
produces a nonempty set of outputs. -/
theorem ModelExec.outputs_nonempty {P : Type u} {V : Type v} [Fintype P] [DecidableEq P]
    (hcard : 2 ≤ Fintype.card P) {m : DistModel} {alg : ModelAlg P V m} {inp : P → V}
    (e : ModelExec alg inp) (hlive : e.allLiveOutput) : e.outputs.Nonempty := by
  have ⟨p, q, hpq⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card P)
  cases m with
  | flp =>
    rcases alg with ⟨S, M, A⟩
    by_cases hp : FlpLive p e.acts
    · rcases hlive p hp with ⟨k, v, hv⟩
      exact ⟨v, k, p, hv⟩
    · have hq : FlpLive q e.acts := by
        by_contra hqf
        exact hpq (e.admissible.atMostOneCrash p q hp hqf)
      rcases hlive q hq with ⟨k, v, hv⟩
      exact ⟨v, k, q, hv⟩
  | sharedMem =>
    rcases alg with ⟨I, RegVal, S, A⟩
    by_cases hp : SmLive p e.sched
    · rcases hlive p hp with ⟨k, v, hv⟩
      exact ⟨v, k, p, hv⟩
    · have hq : SmLive q e.sched := by
        by_contra hqf
        exact hpq (e.admissible.atMostOneCrash p q hp hqf)
      rcases hlive q hq with ⟨k, v, hv⟩
      exact ⟨v, k, q, hv⟩
  | ftr =>
    rcases alg with ⟨S, M, A⟩
    rcases hlive p with ⟨r, v, hv⟩
    exact ⟨v, r, p, hv⟩
  | fts =>
    rcases alg with ⟨S, M, A⟩
    rcases hlive p with ⟨r, v, hv⟩
    exact ⟨v, r, p, hv⟩

/-- An algorithm is terminating if every non-faulty process outputs in every admissible
execution. -/
@[expose] def ModelAlg.Terminating {P : Type u} {V : Type v} [DecidableEq P]
    {m : DistModel} (alg : ModelAlg P V m) : Prop :=
  ∀ (inp : P → V) (e : ModelExec alg inp), e.allLiveOutput

/-- An algorithm solves a colorless task `T` if it is terminating and every admissible execution's
input and output sets satisfy `T.rel` (`main.tex:255-259`). -/
@[expose] def ModelAlg.SolvesTask {P : Type u} {V : Type v} [DecidableEq P]
    {m : DistModel} (alg : ModelAlg P V m) (T : ColorlessTask V) : Prop :=
  alg.Terminating ∧
    ∀ (inp : P → V) (e : ModelExec alg inp), T.rel (Set.range inp) e.outputs

/-- Model `m` solves colorless task `T` on process set `P` if some algorithm in `m` solves `T`. -/
@[expose] def SolvesColorlessTask (P : Type u) (V : Type v) [DecidableEq P]
    (m : DistModel) (T : ColorlessTask V) : Prop :=
  ∃ alg : ModelAlg P V m, alg.SolvesTask T

/-- Operational simulation `B ≤ A` (`Simulates P B A`, `main.tex:146, 247-249`):
every terminating `B`-algorithm compiles to a terminating `A`-algorithm whose admissible executions
on any input `inp` have nonempty output sets contained in those of some admissible `B`-execution
on the same `inp`. Note this operational relation makes no reference to any specific task. -/
structure Simulates (P : Type u) [DecidableEq P] (B A : DistModel) : Prop where
  /-- Operational compiler from terminating `B`-algorithms to terminating `A`-algorithms. -/
  compile : ∀ {V : Type v} (algB : ModelAlg P V B), algB.Terminating →
    ∃ algA : ModelAlg P V A, algA.Terminating ∧
      ∀ (inp : P → V) (eA : ModelExec algA inp),
        ∃ eB : ModelExec algB inp, eA.outputs.Nonempty ∧ eA.outputs ⊆ eB.outputs

/-- Mutual simulation equivalence `A ≡ B` (`main.tex:146, 249`). -/
@[expose] def ModelEquiv (P : Type u) [DecidableEq P] (A B : DistModel) : Prop :=
  Simulates.{u, v} P A B ∧ Simulates.{u, v} P B A

/-- Reflexivity of operational simulation when `2 ≤ Fintype.card P`. -/
theorem Simulates.refl {P : Type u} [Fintype P] [DecidableEq P]
    (hcard : 2 ≤ Fintype.card P) (m : DistModel) : Simulates.{u, v} P m m :=
  ⟨fun algB hTerm =>
    ⟨algB, hTerm, fun inp e => ⟨e, e.outputs_nonempty hcard (hTerm inp e), Set.Subset.rfl⟩⟩⟩

/-- Transitivity of operational simulation: if `C ≤ B` and `B ≤ A`, then `C ≤ A`. -/
theorem Simulates.trans {P : Type u} [DecidableEq P] {A B C : DistModel}
    (hCB : Simulates.{u, v} P C B) (hBA : Simulates.{u, v} P B A) :
    Simulates.{u, v} P C A :=
  ⟨fun algC hTermC => by
    rcases hCB.compile algC hTermC with ⟨algB, hTermB, hSimCB⟩
    rcases hBA.compile algB hTermB with ⟨algA, hTermA, hSimBA⟩
    refine ⟨algA, hTermA, fun inp eA => ?_⟩
    rcases hSimBA inp eA with ⟨eB, hneA, hSubBA⟩
    rcases hSimCB inp eB with ⟨eC, _, hSubCB⟩
    exact ⟨eC, hneA, hSubBA.trans hSubCB⟩⟩

/-- Symmetry of `ModelEquiv`. -/
theorem ModelEquiv.symm {P : Type u} [DecidableEq P] {A B : DistModel}
    (h : ModelEquiv.{u, v} P A B) : ModelEquiv.{u, v} P B A :=
  ⟨h.2, h.1⟩

/-- Transitivity of `ModelEquiv`. -/
theorem ModelEquiv.trans {P : Type u} [DecidableEq P] {A B C : DistModel}
    (hAB : ModelEquiv.{u, v} P A B) (hBC : ModelEquiv.{u, v} P B C) :
    ModelEquiv.{u, v} P A C :=
  ⟨hAB.1.trans hBC.1, hBC.2.trans hAB.2⟩

/-- **Lemma 2.1 (`main.tex:267-269`)**: For any two models `A` and `B` among the four models of
Section 2, if `B ≤ A` (`A` simulates `B`), then `A` solves all colorless tasks that `B` solves. -/
theorem solvesColorlessTask_of_simulates {P : Type u} {V : Type v} [DecidableEq P]
    {A B : DistModel} (hSim : Simulates.{u, v} P B A) (T : ColorlessTask V)
    (hB : SolvesColorlessTask P V B T) : SolvesColorlessTask P V A T := by
  rcases hB with ⟨algB, hTermB, hTaskB⟩
  rcases hSim.compile algB hTermB with ⟨algA, hTermA, hCorr⟩
  refine ⟨algA, hTermA, fun inp eA => ?_⟩
  rcases hCorr inp eA with ⟨eB, hne, hSub⟩
  exact T.downward_closed (hTaskB inp eB) hne hSub

/-- Equivalent models solve the exact same colorless tasks (`main.tex:143, 244`). -/
theorem solvesColorlessTask_iff_of_equiv {P : Type u} {V : Type v} [DecidableEq P]
    {A B : DistModel} (hEq : ModelEquiv.{u, v} P A B) (T : ColorlessTask V) :
    SolvesColorlessTask P V A T ↔ SolvesColorlessTask P V B T :=
  ⟨solvesColorlessTask_of_simulates hEq.1 T, solvesColorlessTask_of_simulates hEq.2 T⟩

end

end Papers.arxiv_2305_02295
