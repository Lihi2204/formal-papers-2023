module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Nowak, Vlad Rusu, "While Loops in
   Coq", arXiv:2309.13802, https://arxiv.org/abs/2309.13802, DOI:
   https://doi.org/10.4204/EPTCS.389.8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Notation

/-!
# Monads for Possibly Nonterminating Stateful Computation

This module formalizes Section 2 (`sec:monad`) of David Nowak and Vlad Rusu,
*While Loops in Coq* (`arXiv:2309.13802`, `main.tex`, lines 105–275).

We define the reader monad `Reader T A := T → A` and the termination-state monad
`Program T A := T → Option (A × T)`, together with their monadic operations (`ret`, `rbind`,
`get`, `readerToProgram`, `pbind`, `pseq`, `put`), algebraic monad laws, and the register-memory
machine state `MachineState` (`State` in `main.tex:208`) with its register and memory primitives
for the linked-list length running example.

## Main definitions

- `Papers.arxiv_2309_13802.Reader`: state-reading side-effect-free computation `T → A`.
- `Papers.arxiv_2309_13802.Program`: possibly nonterminating stateful computation
  `T → Option (A × T)`, with `Option.none` modeling nontermination.
- `Papers.arxiv_2309_13802.ret`, `rbind`, `get`, `readerToProgram`, `pbind`, `pseq`, `put`:
  monad operations and coercion from `Reader` to `Program`.
- `Papers.arxiv_2309_13802.MachineState`: machine state with two natural-number registers
  `reg1`, `reg2` and unbounded memory `memory : ℕ → ℕ`.
- `readReg1`, `writeReg1`, `readReg2`, `writeReg2`, `incrReg2`, `readAddr`: machine primitives.

## Main results

- Monad laws for `Reader` (`rbind_ret_left`, `rbind_ret_right`, `rbind_assoc`) and `Program`
  (`pbind_ret_left`, `pbind_ret_right`, `pbind_assoc`).
- Homomorphism compatibility of `readerToProgram` with `rbind` (`readerToProgram_rbind`).
-/

public section

namespace Papers.arxiv_2309_13802

universe u v w z

section Monads

/-- The reader monad `reader A := T → A` for side-effect-free state-aware computations
(`main.tex:114`). -/
abbrev Reader (T : Type u) (A : Type v) : Type (max u v) := T → A

/-- Trivial reader computation `ret` ignoring the state (`main.tex:124`). -/
def ret {T : Type u} {A : Type v} (a : A) : Reader T A :=
  fun _ ↦ a

/-- Sequencing `rbind` for the reader monad (`main.tex:132–133`). -/
def rbind {T : Type u} {A : Type v} {B : Type w}
    (m : Reader T A) (f : A → Reader T B) : Reader T B :=
  fun s ↦ f (m s) s

/-- State-reading primitive `get` of the reader monad (`main.tex:139`). -/
def get {T : Type u} : Reader T T :=
  fun s ↦ s

/-- Evaluation lemma for `ret`. -/
theorem ret_apply {T : Type u} {A : Type v} (a : A) (s : T) : ret a s = a := by
  rw [ret]

/-- Evaluation lemma for `rbind`. -/
theorem rbind_apply {T : Type u} {A : Type v} {B : Type w}
    (m : Reader T A) (f : A → Reader T B) (s : T) : rbind m f s = f (m s) s := by
  rw [rbind]

/-- Evaluation lemma for `get`. -/
theorem get_apply {T : Type u} (s : T) : get s = s := by
  rw [get]

/-- Left unit law for the reader monad. -/
@[simp]
theorem rbind_ret_left {T : Type u} {A : Type v} {B : Type w}
    (a : A) (f : A → Reader T B) : rbind (ret a) f = f a := by
  funext s
  rw [rbind_apply, ret_apply]

/-- Right unit law for the reader monad. -/
@[simp]
theorem rbind_ret_right {T : Type u} {A : Type v} (m : Reader T A) :
    rbind m ret = m := by
  funext s
  rw [rbind_apply, ret_apply]

/-- Associativity law for the reader monad. -/
theorem rbind_assoc {T : Type u} {A : Type v} {B : Type w} {C : Type z}
    (m : Reader T A) (f : A → Reader T B) (g : B → Reader T C) :
    rbind (rbind m f) g = rbind m (fun a ↦ rbind (f a) g) := by
  funext s
  rw [rbind_apply, rbind_apply, rbind_apply, rbind_apply]

/-- The termination-state monad `program A := T → Option (A × T)`, where `Option.none` models
nontermination (`main.tex:157`). -/
abbrev Program (T : Type u) (A : Type v) : Type (max u v) := T → Option (A × T)

/-- Embedding `reader_to_program` of a reader computation into a terminating stateful program
(`main.tex:168–169`). -/
def readerToProgram {T : Type u} {A : Type v} (m : Reader T A) : Program T A :=
  fun s ↦ some (m s, s)

/-- Sequencing `bind` for the termination-state monad (`main.tex:181–182`). -/
def pbind {T : Type u} {A : Type v} {B : Type w}
    (m : Program T A) (f : A → Program T B) : Program T B :=
  fun s ↦
    match m s with
    | none => none
    | some (a, s') => f a s'

/-- Sequential composition `m ;; f` discarding the intermediate result (`main.tex:222`). -/
def pseq {T : Type u} {A : Type v} {B : Type w}
    (m : Program T A) (f : Program T B) : Program T B :=
  pbind m (fun _ ↦ f)

/-- State-updating primitive `put` of the termination-state monad (`main.tex:194`). -/
def put {T : Type u} (s : T) : Program T Unit :=
  fun _ ↦ some ((), s)

/-- Evaluation lemma for `readerToProgram`. -/
theorem readerToProgram_apply {T : Type u} {A : Type v} (m : Reader T A) (s : T) :
    readerToProgram m s = some (m s, s) := by
  rw [readerToProgram]

/-- Evaluation lemma for `pbind`. -/
theorem pbind_apply {T : Type u} {A : Type v} {B : Type w}
    (m : Program T A) (f : A → Program T B) (s : T) :
    pbind m f s = match m s with | none => none | some (a, s') => f a s' := by
  rw [pbind]
  rfl

/-- Evaluation of `pbind` when the first computation does not terminate. -/
theorem pbind_eq_none_of_none {T : Type u} {A : Type v} {B : Type w}
    {m : Program T A} {f : A → Program T B} {s : T} (hm : m s = none) :
    pbind m f s = none := by
  rw [pbind_apply, hm]

/-- Evaluation of `pbind` when the first computation terminates with `(a, s')`. -/
theorem pbind_eq_of_some {T : Type u} {A : Type v} {B : Type w}
    {m : Program T A} {f : A → Program T B} {s s' : T} {a : A} (hm : m s = some (a, s')) :
    pbind m f s = f a s' := by
  rw [pbind_apply, hm]

/-- Characterization of termination of `pbind m f` at state `s`. -/
theorem pbind_eq_some_iff {T : Type u} {A : Type v} {B : Type w}
    {m : Program T A} {f : A → Program T B} {s s'' : T} {b : B} :
    pbind m f s = some (b, s'') ↔ ∃ a s', m s = some (a, s') ∧ f a s' = some (b, s'') := by
  rw [pbind_apply]
  cases hm : m s with
  | none =>
    simp
  | some p =>
    rcases p with ⟨a, s'⟩
    constructor
    · intro h
      exact ⟨a, s', rfl, h⟩
    · rintro ⟨a', s₁, h1, h2⟩
      injection h1 with h1'
      injection h1' with ha hs
      subst ha
      subst hs
      exact h2

/-- Evaluation lemma for `pseq`. -/
theorem pseq_apply {T : Type u} {A : Type v} {B : Type w}
    (m : Program T A) (f : Program T B) (s : T) :
    pseq m f s = pbind m (fun _ ↦ f) s := by
  rw [pseq]

/-- Characterization of termination of `pseq m f` at state `s`. -/
theorem pseq_eq_some_iff {T : Type u} {A : Type v} {B : Type w}
    {m : Program T A} {f : Program T B} {s s'' : T} {b : B} :
    pseq m f s = some (b, s'') ↔ ∃ a s', m s = some (a, s') ∧ f s' = some (b, s'') := by
  rw [pseq_apply]
  exact pbind_eq_some_iff

/-- Evaluation lemma for `put`. -/
theorem put_apply {T : Type u} (s₀ s : T) : put s₀ s = some ((), s₀) := by
  rw [put]

/-- Left unit law for `Program` with respect to `readerToProgram (ret a)`. -/
@[simp]
theorem pbind_ret_left {T : Type u} {A : Type v} {B : Type w}
    (a : A) (f : A → Program T B) :
    pbind (readerToProgram (ret a)) f = f a := by
  funext s
  rw [pbind_apply, readerToProgram_apply, ret_apply]

/-- Right unit law for `Program` with respect to `readerToProgram ∘ ret`. -/
@[simp]
theorem pbind_ret_right {T : Type u} {A : Type v} (m : Program T A) :
    pbind m (fun a ↦ readerToProgram (ret a)) = m := by
  funext s
  rw [pbind_apply]
  cases m s with
  | none => rfl
  | some p =>
    rcases p with ⟨a, s'⟩
    dsimp only
    rw [readerToProgram_apply, ret_apply]

/-- Associativity law for `pbind`. -/
theorem pbind_assoc {T : Type u} {A : Type v} {B : Type w} {C : Type z}
    (m : Program T A) (f : A → Program T B) (g : B → Program T C) :
    pbind (pbind m f) g = pbind m (fun a ↦ pbind (f a) g) := by
  funext s
  rw [pbind_apply, pbind_apply, pbind_apply]
  cases m s with
  | none => rfl
  | some p =>
    rcases p with ⟨a, s'⟩
    dsimp only
    rw [pbind_apply]

/-- Sequencing a `Reader` computation inside `Program` evaluates the reader on the current state
without modifying it. -/
theorem pbind_readerToProgram {T : Type u} {A : Type v} {B : Type w}
    (m : Reader T A) (f : A → Program T B) (s : T) :
    pbind (readerToProgram m) f s = f (m s) s := by
  rw [pbind_apply, readerToProgram_apply]

/-- `readerToProgram` preserves monadic sequencing from `Reader` to `Program`. -/
theorem readerToProgram_rbind {T : Type u} {A : Type v} {B : Type w}
    (m : Reader T A) (f : A → Reader T B) :
    readerToProgram (rbind m f) = pbind (readerToProgram m) (fun a ↦ readerToProgram (f a)) := by
  funext s
  rw [readerToProgram_apply, rbind_apply, pbind_readerToProgram, readerToProgram_apply]

end Monads

section RunningExamplePrimitives

/-- Machine state `State` for the linked-list running example, consisting of two natural-number
registers `reg1`, `reg2` and an unbounded memory `memory : ℕ → ℕ` (`main.tex:208`). -/
@[ext]
structure MachineState where
  /-- First register (`reg1`), holding the current linked-list address. -/
  reg1 : ℕ
  /-- Second register (`reg2`), accumulating the linked-list length. -/
  reg2 : ℕ
  /-- Unbounded memory mapping natural-number addresses to stored natural-number values. -/
  memory : ℕ → ℕ

/-- Read the first register `reg1` (`main.tex:216`). -/
def readReg1 : Reader MachineState ℕ :=
  rbind get (fun s ↦ ret s.reg1)

/-- Write a value to the first register `reg1` (`main.tex:216`). -/
def writeReg1 (v : ℕ) : Program MachineState Unit :=
  pbind (readerToProgram get) (fun s ↦ put { s with reg1 := v })

/-- Read the second register `reg2` (`main.tex:216`). -/
def readReg2 : Reader MachineState ℕ :=
  rbind get (fun s ↦ ret s.reg2)

/-- Write a value to the second register `reg2` (`main.tex:216`). -/
def writeReg2 (v : ℕ) : Program MachineState Unit :=
  pbind (readerToProgram get) (fun s ↦ put { s with reg2 := v })

/-- Increment the second register `reg2` by `1` (`main.tex:216`). -/
def incrReg2 : Program MachineState Unit :=
  pbind (readerToProgram readReg2) (fun v ↦ writeReg2 (v + 1))

/-- Read the memory contents at address `curr` (`main.tex:217`). -/
def readAddr (curr : ℕ) : Reader MachineState ℕ :=
  rbind get (fun s ↦ ret (s.memory curr))

/-- Evaluation of `readReg1`. -/
theorem readReg1_apply (s : MachineState) : readReg1 s = s.reg1 := by
  rw [readReg1, rbind_apply, get_apply, ret_apply]

/-- Evaluation of `writeReg1`. -/
theorem writeReg1_apply (v : ℕ) (s : MachineState) :
    writeReg1 v s = some ((), { s with reg1 := v }) := by
  rw [writeReg1, pbind_readerToProgram, get_apply, put_apply]

/-- Evaluation of `readReg2`. -/
theorem readReg2_apply (s : MachineState) : readReg2 s = s.reg2 := by
  rw [readReg2, rbind_apply, get_apply, ret_apply]

/-- Evaluation of `writeReg2`. -/
theorem writeReg2_apply (v : ℕ) (s : MachineState) :
    writeReg2 v s = some ((), { s with reg2 := v }) := by
  rw [writeReg2, pbind_readerToProgram, get_apply, put_apply]

/-- Evaluation of `incrReg2`. -/
theorem incrReg2_apply (s : MachineState) :
    incrReg2 s = some ((), { s with reg2 := s.reg2 + 1 }) := by
  rw [incrReg2, pbind_readerToProgram, readReg2_apply, writeReg2_apply]

/-- Evaluation of `readAddr`. -/
theorem readAddr_apply (curr : ℕ) (s : MachineState) : readAddr curr s = s.memory curr := by
  rw [readAddr, rbind_apply, get_apply, ret_apply]

end RunningExamplePrimitives

end Papers.arxiv_2309_13802
