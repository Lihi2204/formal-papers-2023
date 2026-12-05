module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duncan Adamson, "Ranking and Unranking
   k-subsequence universal words", arXiv:2304.04583 (v1), https://arxiv.org/abs/2304.04583.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04583.Counting
public import PaperLib.Combinatorics.Network.ArborescencePacking.Defs

import Mathlib.Data.Nat.Log

/-!
# Bounded-Word RAM Model, Bit-Width Bounds, and Streaming Arch-Step Gadget

Word-size bit-width bounds ($O(n \log \sigma)$), structured bounded-word RAM execution
combinators, and the constant-time streaming arch-state transition gadget for Duncan Adamson,
*"Ranking and Unranking k-subsequence universal words"* (`arXiv:2304.04583v1`).

## Main declarations

- `Papers.«arxiv-2304.04583».wordSizeBound`,
  `Papers.«arxiv-2304.04583».clog_wordSizeBound_le`:
  Word-RAM word bound $\max(n + \sigma + 4, \sigma^n + 1)$ and its $O(n \log \sigma)$ bit-width
  bound (Section 1, lines 111–114).
- `Papers.«arxiv-2304.04583».Stmt`, `Papers.«arxiv-2304.04583».Executes`,
  `Papers.«arxiv-2304.04583».executes_seq`,
  `Papers.«arxiv-2304.04583».executes_block_of_guard`,
  `Papers.«arxiv-2304.04583».executes_ifLt_true`,
  `Papers.«arxiv-2304.04583».executes_ifLt_false`,
  `Papers.«arxiv-2304.04583».executes_whileLt`,
  `Papers.«arxiv-2304.04583».toProgram_outputsWithin`:
  structured imperative AST and Hoare-style step-bounded Word-RAM proof combinators.
- `Papers.«arxiv-2304.04583».archStep`, `Papers.«arxiv-2304.04583».archScan`,
  `Papers.«arxiv-2304.04583».archScan_eq_sigmaArchFactorisation`,
  `Papers.«arxiv-2304.04583».archStepStmt`, `Papers.«arxiv-2304.04583».executes_archStep`:
  streaming arch-factorisation state transition and its 11-step Word-RAM implementation.
- `Papers.«arxiv-2304.04583».initState_word_mem`, `Papers.«arxiv-2304.04583».wordInput_lt_W`:
  input-memory lookup (`initState_word_mem`) and word-bound helpers for `[n, σ] ++ w`.

## Source correspondence

- `main_DAC.tex` (`arXiv:2304.04583v1`):
  - Section 1 (`\label{sec:intro}`, lines 110–114): `wordSizeBound`, `clog_wordSizeBound_le`.
  - Section 2 (`\label{sec:prelims}`, lines 179–182, `\label{thm:arch}`): `archStep`,
    `archScan`, `archScan_eq_sigmaArchFactorisation`, `archStepStmt`, `executes_archStep`.
-/

public section

namespace Papers.arxiv_2304_04583

open PaperLib.Computability

/-! ### 1. Word-Size Bound ($O(\log(\sigma^n)) = O(n \log \sigma)$) -/

/-- Sufficient Word-RAM word bound `max (n + σ + 4) (σ ^ n + 1)` accommodating input indices,
alphabet symbols, and counts up to $\sigma^n$. -/
@[expose] def wordSizeBound (n σ : ℕ) : ℕ := max (n + σ + 4) (σ ^ n + 1)

/-- Definitional unfolding of `wordSizeBound`. -/
theorem wordSizeBound_def (n σ : ℕ) :
    wordSizeBound n σ = max (n + σ + 4) (σ ^ n + 1) := rfl

private lemma self_add_one_le_two_pow : ∀ n : ℕ, n + 1 ≤ 2 ^ n
  | 0 => le_rfl
  | n + 1 => by
    have ih := self_add_one_le_two_pow n; have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [pow_succ']; omega

/-- For `1 ≤ n` and `1 ≤ σ`, `Nat.clog 2 (wordSizeBound n σ) ≤ n * Nat.clog 2 (σ + 1) + 4`,
formalizing the $O(n \log \sigma)$ word-size bit-width bound. -/
theorem clog_wordSizeBound_le {n σ : ℕ} (hn : 1 ≤ n) (hσ : 1 ≤ σ) :
    Nat.clog 2 (wordSizeBound n σ) ≤ n * Nat.clog 2 (σ + 1) + 4 := by
  rw [wordSizeBound_def, Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  set b := Nat.clog 2 (σ + 1)
  have hb_pos : 1 ≤ b := Nat.clog_pos (by decide : 1 < 2) (by omega)
  have hσ_le : σ + 1 ≤ 2 ^ b := Nat.le_pow_clog (by decide : 1 < 2) (σ + 1)
  have h2_nb_pos : 1 ≤ 2 ^ (n * b) := Nat.one_le_two_pow
  have h1 : n + 1 ≤ 2 ^ (n * b) := (self_add_one_le_two_pow n).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right n hb_pos))
  have h2 : σ + 1 ≤ 2 ^ (n * b) :=
    hσ_le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left b hn))
  have h3 : σ ^ n ≤ 2 ^ (n * b) := calc
    σ ^ n ≤ (σ + 1) ^ n := Nat.pow_le_pow_left (by omega) n
    _ ≤ (2 ^ b) ^ n := Nat.pow_le_pow_left hσ_le n
    _ = 2 ^ (n * b) := by rw [← pow_mul, Nat.mul_comm]
  have hpow4 : 2 ^ (n * b + 4) = 16 * 2 ^ (n * b) := by rw [pow_add, Nat.mul_comm]; rfl
  rw [hpow4]; exact max_le (by omega) (by omega)

/-! ### 2. Structured Word-RAM Combinators -/

/-- Structured imperative AST compiling into `WordRAM.Instr` sequences. -/
inductive Stmt : Type where
  | block (is : List WordRAM.Instr)
  | seq (s₁ s₂ : Stmt)
  | ifLt (r1 r2 : ℕ) (sThen sElse : Stmt)
  | whileLt (r1 r2 : ℕ) (body : Stmt)

/-- Number of compiled `WordRAM.Instr` instructions emitted by a `Stmt`. -/
@[expose] def Stmt.size : Stmt → ℕ
  | .block is => is.length
  | .seq s₁ s₂ => s₁.size + s₂.size
  | .ifLt _ _ sThen sElse => sThen.size + sElse.size + 2
  | .whileLt _ _ body => body.size + 3

@[simp] theorem Stmt.size_block (is : List WordRAM.Instr) :
    (Stmt.block is).size = is.length := rfl

@[simp] theorem Stmt.size_seq (s₁ s₂ : Stmt) :
    (Stmt.seq s₁ s₂).size = s₁.size + s₂.size := rfl

@[simp] theorem Stmt.size_ifLt (r1 r2 : ℕ) (sThen sElse : Stmt) :
    (Stmt.ifLt r1 r2 sThen sElse).size = sThen.size + sElse.size + 2 := rfl

@[simp] theorem Stmt.size_whileLt (r1 r2 : ℕ) (body : Stmt) :
    (Stmt.whileLt r1 r2 body).size = body.size + 3 := rfl

/-- Relocatable compilation of `Stmt` starting at program counter `base`. -/
@[expose] def Stmt.compile (base : ℕ) : Stmt → List WordRAM.Instr
  | .block is => is
  | .seq s₁ s₂ => s₁.compile base ++ s₂.compile (base + s₁.size)
  | .ifLt r1 r2 sThen sElse =>
    let thenPC := base + sElse.size + 2
    ([.jumpIfLt r1 r2 thenPC] ++ sElse.compile (base + 1)) ++
      ([.jump (thenPC + sThen.size)] ++ sThen.compile thenPC)
  | .whileLt r1 r2 body =>
    let bodyPC := base + 2
    ([.jumpIfLt r1 r2 bodyPC, .jump (bodyPC + body.size + 1)] ++ body.compile bodyPC) ++
      [.jump base]

/-- Length of compiled instruction list equals `Stmt.size`. -/
theorem length_compile (s : Stmt) (base : ℕ) : (s.compile base).length = s.size := by
  induction s generalizing base with
  | block _ => rfl
  | seq _ _ ih₁ ih₂ => simp [Stmt.compile, Stmt.size, ih₁, ih₂]
  | ifLt _ _ _ _ ih₁ ih₂ => simp [Stmt.compile, Stmt.size, ih₁, ih₂]; omega
  | whileLt _ _ _ ih => simp [Stmt.compile, Stmt.size, ih]

/-- Package a top-level `Stmt` with a trailing `.halt` instruction into a
`WordRAM.Program`. -/
@[expose] def Stmt.toProgram (numRegs : ℕ) (s : Stmt) : WordRAM.Program where
  numRegs := numRegs; code := s.compile 0 ++ [.halt]

/-- Predicate asserting that `P.code[base .. base + s.size - 1]` matches `s.compile base`. -/
@[expose] def CodeSlice (P : WordRAM.Program) (base : ℕ) (s : Stmt) : Prop :=
  ∀ i < s.size, P.code[base + i]? = (s.compile base)[i]?

/-- Hoare-style step-bounded execution specification for structured statement `s`. -/
@[expose] def Executes (W : ℕ) (P : WordRAM.Program) (s : Stmt) (steps : ℕ)
    (st st' : WordRAM.State) : Prop :=
  st'.pc = st.pc + s.size ∧
  (CodeSlice P st.pc s → st.pc + s.size < W →
    ∃ t ≤ steps, WordRAM.runSteps W P t st = some st')

/-- Monotonicity of `Executes` in the step budget. -/
theorem Executes.mono_steps {W : ℕ} {P : WordRAM.Program} {s : Stmt}
    {k₁ k₂ : ℕ} {st st' : WordRAM.State}
    (h : Executes W P s k₁ st st') (hle : k₁ ≤ k₂) : Executes W P s k₂ st st' :=
  ⟨h.1, fun hsl hW ↦ let ⟨t, ht, hr⟩ := h.2 hsl hW; ⟨t, ht.trans hle, hr⟩⟩

private lemma runSteps_add (W : ℕ) (P : WordRAM.Program) (t₁ t₂ : ℕ)
    (st : WordRAM.State) :
    WordRAM.runSteps W P (t₁ + t₂) st =
      (WordRAM.runSteps W P t₁ st).bind (WordRAM.runSteps W P t₂) := by
  induction t₁ generalizing st with
  | zero => simp
  | succ t₁ ih =>
    by_cases hs : P.IsHalted st
    · simp [WordRAM.runSteps_of_isHalted hs]
    · rw [Nat.succ_add, WordRAM.runSteps_succ_of_not_isHalted hs,
        WordRAM.runSteps_succ_of_not_isHalted hs, Option.bind_assoc]
      congr 1; funext st₁; exact ih st₁

private lemma codeSlice_sub {P : WordRAM.Program} {base off : ℕ} {s s' : Stmt}
    (h : CodeSlice P base s) (hoff : off + s'.size ≤ s.size)
    (heq : ∀ i < s'.size, (s.compile base)[off + i]? = (s'.compile (base + off))[i]?) :
    CodeSlice P (base + off) s' := fun i hi ↦ by
  have h1 := h (off + i) (by omega); rwa [← Nat.add_assoc, heq i hi] at h1

private lemma step?_eq_match (W : ℕ) (P : WordRAM.Program) (st : WordRAM.State) :
    WordRAM.step? W P st =
      match P.code[st.pc]? with
      | none => none
      | some instr =>
        let R := P.numRegs
        let r := st.regs
        match instr with
        | .loadConst d val =>
          if d < R ∧ val < W then
            some { st with pc := st.pc + 1, regs := Function.update st.regs d val }
          else none
        | .move d src =>
          if src < R then
            if d < R ∧ r src < W then
              some { st with pc := st.pc + 1, regs := Function.update st.regs d (r src) }
            else none
          else none
        | .add d r1 r2 =>
          if r1 < R ∧ r2 < R then
            if d < R ∧ r r1 + r r2 < W then
              some { st with pc := st.pc + 1, regs := Function.update st.regs d (r r1 + r r2) }
            else none
          else none
        | .sub d r1 r2 =>
          if r1 < R ∧ r2 < R ∧ r r2 ≤ r r1 then
            if d < R ∧ r r1 - r r2 < W then
              some { st with pc := st.pc + 1, regs := Function.update st.regs d (r r1 - r r2) }
            else none
          else none
        | .mul d r1 r2 =>
          if r1 < R ∧ r2 < R then
            if d < R ∧ r r1 * r r2 < W then
              some { st with pc := st.pc + 1, regs := Function.update st.regs d (r r1 * r r2) }
            else none
          else none
        | .div d r1 r2 =>
          if r1 < R ∧ r2 < R ∧ 0 < r r2 then
            if d < R ∧ r r1 / r r2 < W then
              some { st with pc := st.pc + 1, regs := Function.update st.regs d (r r1 / r r2) }
            else none
          else none
        | .mod d r1 r2 =>
          if r1 < R ∧ r2 < R ∧ 0 < r r2 then
            if d < R ∧ r r1 % r r2 < W then
              some { st with pc := st.pc + 1, regs := Function.update st.regs d (r r1 % r r2) }
            else none
          else none
        | .bitAnd d r1 r2 =>
          if r1 < R ∧ r2 < R then
            if d < R ∧ r r1 &&& r r2 < W then
              some { st with pc := st.pc + 1, regs := Function.update st.regs d (r r1 &&& r r2) }
            else none
          else none
        | .bitOr d r1 r2 =>
          if r1 < R ∧ r2 < R then
            if d < R ∧ r r1 ||| r r2 < W then
              some { st with pc := st.pc + 1, regs := Function.update st.regs d (r r1 ||| r r2) }
            else none
          else none
        | .bitXor d r1 r2 =>
          if r1 < R ∧ r2 < R then
            if d < R ∧ r r1 ^^^ r r2 < W then
              some { st with pc := st.pc + 1, regs := Function.update st.regs d (r r1 ^^^ r r2) }
            else none
          else none
        | .shl d r1 r2 =>
          if r1 < R ∧ r2 < R ∧ r r2 < max 1 (Nat.clog 2 W) then
            if d < R ∧ r r1 <<< r r2 < W then
              some { st with pc := st.pc + 1, regs := Function.update st.regs d (r r1 <<< r r2) }
            else none
          else none
        | .shr d r1 r2 =>
          if r1 < R ∧ r2 < R ∧ r r2 < max 1 (Nat.clog 2 W) then
            if d < R ∧ r r1 >>> r r2 < W then
              some { st with pc := st.pc + 1, regs := Function.update st.regs d (r r1 >>> r r2) }
            else none
          else none
        | .loadInd d a =>
          if a < R ∧ r a < W then
            if d < R ∧ st.mem (r a) < W then
              some { st with pc := st.pc + 1, regs := Function.update st.regs d (st.mem (r a)) }
            else none
          else none
        | .storeInd a v =>
          if a < R ∧ v < R ∧ r a < W ∧ r v < W then
            some { st with pc := st.pc + 1, mem := Function.update st.mem (r a) (r v) }
          else none
        | .jump tgt => if tgt < W then some { st with pc := tgt } else none
        | .jumpIfZero c tgt =>
          if c < R then
            if r c = 0 then (if tgt < W then some { st with pc := tgt } else none)
            else some { st with pc := st.pc + 1 }
          else none
        | .jumpIfLt r1 r2 tgt =>
          if r1 < R ∧ r2 < R then
            if r r1 < r r2 then (if tgt < W then some { st with pc := tgt } else none)
            else some { st with pc := st.pc + 1 }
          else none
        | .halt => some st :=
  rfl

/-- Sequential composition rule for `Executes`. -/
theorem executes_seq {W : ℕ} {P : WordRAM.Program} {s₁ s₂ : Stmt} {k₁ k₂ : ℕ}
    {st₀ st₁ st₂ : WordRAM.State}
    (h₁ : Executes W P s₁ k₁ st₀ st₁) (h₂ : Executes W P s₂ k₂ st₁ st₂) :
    Executes W P (.seq s₁ s₂) (k₁ + k₂) st₀ st₂ :=
  ⟨by simp [Stmt.size, h₁.1, h₂.1]; omega, fun hsl hW ↦ by
    have hpc1 : st₁.pc = st₀.pc + s₁.size := h₁.1
    have hsl₁ : CodeSlice P st₀.pc s₁ := by
      simpa using codeSlice_sub hsl (off := 0) (by simp [Stmt.size]) fun i hi ↦ by
        simp only [Stmt.compile, Nat.zero_add, Nat.add_zero]
        rw [List.getElem?_append_left (by rw [length_compile]; exact hi)]
    have hsl₂ : CodeSlice P (st₀.pc + s₁.size) s₂ :=
      codeSlice_sub hsl (off := s₁.size) (by simp [Stmt.size]) fun i hi ↦ by
        simp only [Stmt.compile]
        rw [List.getElem?_append_right (by rw [length_compile]; omega), length_compile,
          Nat.add_sub_cancel_left]
    obtain ⟨t₁, ht₁, hr₁⟩ := h₁.2 hsl₁ (by simp [Stmt.size] at hW; omega)
    obtain ⟨t₂, ht₂, hr₂⟩ := h₂.2 (hpc1 ▸ hsl₂) (by simp [Stmt.size] at hW; omega)
    exact ⟨t₁ + t₂, Nat.add_le_add ht₁ ht₂, by rw [runSteps_add, hr₁, Option.bind_some, hr₂]⟩⟩

/-- Empty instruction block executes in 0 steps. -/
theorem executes_block_nil (W : ℕ) (P : WordRAM.Program)
    (st : WordRAM.State) : Executes W P (.block []) 0 st st :=
  ⟨rfl, fun _ _ ↦ ⟨0, le_rfl, rfl⟩⟩

private lemma executes_block_step {W : ℕ} {P : WordRAM.Program}
    {i : WordRAM.Instr} {is : List WordRAM.Instr}
    {k : ℕ} {st st₂ : WordRAM.State} (hne : i ≠ .halt) (hk : k = is.length + 1)
    (hstep : P.code[st.pc]? = some i →
      ∃ st₁, WordRAM.step? W P st = some st₁ ∧ st₁.pc = st.pc + 1 ∧
        Executes W P (.block is) is.length st₁ st₂)
    (hpc₂ : st₂.pc = st.pc + (i :: is).length) :
    Executes W P (.block (i :: is)) k st st₂ := hk ▸
  ⟨hpc₂, fun hsl hW ↦ by
    have hcode : P.code[st.pc]? = some i := by
      simpa [Stmt.compile] using hsl 0 (by simp [Stmt.size])
    obtain ⟨st₁, hs, hpc, hrest⟩ := hstep hcode
    have hnh : ¬ P.IsHalted st := by simp [WordRAM.Program.isHalted_iff, hcode, hne]
    have hsl' : CodeSlice P st₁.pc (.block is) := fun j hj ↦ by
      have h1 := hsl (j + 1) (by simp [Stmt.size] at hj ⊢; omega)
      rw [show st.pc + (j + 1) = st₁.pc + j by omega] at h1; simpa [Stmt.compile] using h1
    obtain ⟨t, ht, hr⟩ := hrest.2 hsl' (by simp [Stmt.size] at hW ⊢; omega)
    exact ⟨1 + t, by omega,
      by rw [runSteps_add, WordRAM.runSteps_succ_of_not_isHalted hnh, hs]; simpa using hr⟩⟩

/-- Pure state transition of a non-branching Word-RAM instruction. -/
@[expose] def stepState (i : WordRAM.Instr) (st : WordRAM.State) :
    WordRAM.State :=
  match i with
  | .loadConst d val => { st with pc := st.pc + 1, regs := Function.update st.regs d val }
  | .move d src => { st with pc := st.pc + 1, regs := Function.update st.regs d (st.regs src) }
  | .add d r1 r2 =>
    { st with pc := st.pc + 1, regs := Function.update st.regs d (st.regs r1 + st.regs r2) }
  | .sub d r1 r2 =>
    { st with pc := st.pc + 1, regs := Function.update st.regs d (st.regs r1 - st.regs r2) }
  | .mul d r1 r2 =>
    { st with pc := st.pc + 1, regs := Function.update st.regs d (st.regs r1 * st.regs r2) }
  | .loadInd d a =>
    { st with pc := st.pc + 1, regs := Function.update st.regs d (st.mem (st.regs a)) }
  | .storeInd a v =>
    { st with pc := st.pc + 1, mem := Function.update st.mem (st.regs a) (st.regs v) }
  | _ => st

@[simp] theorem stepState_def (i : WordRAM.Instr) (st : WordRAM.State) :
    stepState i st =
      match i with
      | .loadConst d val => { st with pc := st.pc + 1, regs := Function.update st.regs d val }
      | .move d src => { st with pc := st.pc + 1, regs := Function.update st.regs d (st.regs src) }
      | .add d r1 r2 =>
        { st with pc := st.pc + 1, regs := Function.update st.regs d (st.regs r1 + st.regs r2) }
      | .sub d r1 r2 =>
        { st with pc := st.pc + 1, regs := Function.update st.regs d (st.regs r1 - st.regs r2) }
      | .mul d r1 r2 =>
        { st with pc := st.pc + 1, regs := Function.update st.regs d (st.regs r1 * st.regs r2) }
      | .loadInd d a =>
        { st with pc := st.pc + 1, regs := Function.update st.regs d (st.mem (st.regs a)) }
      | .storeInd a v =>
        { st with pc := st.pc + 1, mem := Function.update st.mem (st.regs a) (st.regs v) }
      | _ => st :=
  rfl

/-- Word-bound and register-range guard for a single non-branching Word-RAM instruction. -/
@[expose] def stepGuard (W R : ℕ) (i : WordRAM.Instr) (st : WordRAM.State) : Prop :=
  match i with
  | .loadConst d val => d < R ∧ val < W
  | .move d src => src < R ∧ d < R ∧ st.regs src < W
  | .add d r1 r2 => r1 < R ∧ r2 < R ∧ d < R ∧ st.regs r1 + st.regs r2 < W
  | .sub d r1 r2 => r1 < R ∧ r2 < R ∧ st.regs r2 ≤ st.regs r1 ∧ d < R ∧ st.regs r1 - st.regs r2 < W
  | .mul d r1 r2 => r1 < R ∧ r2 < R ∧ d < R ∧ st.regs r1 * st.regs r2 < W
  | .loadInd d a => a < R ∧ st.regs a < W ∧ d < R ∧ st.mem (st.regs a) < W
  | .storeInd a v => a < R ∧ v < R ∧ st.regs a < W ∧ st.regs v < W
  | _ => False

@[simp] theorem stepGuard_def (W R : ℕ) (i : WordRAM.Instr) (st : WordRAM.State) :
    stepGuard W R i st =
      match i with
      | .loadConst d val => d < R ∧ val < W
      | .move d src => src < R ∧ d < R ∧ st.regs src < W
      | .add d r1 r2 => r1 < R ∧ r2 < R ∧ d < R ∧ st.regs r1 + st.regs r2 < W
      | .sub d r1 r2 =>
        r1 < R ∧ r2 < R ∧ st.regs r2 ≤ st.regs r1 ∧ d < R ∧ st.regs r1 - st.regs r2 < W
      | .mul d r1 r2 => r1 < R ∧ r2 < R ∧ d < R ∧ st.regs r1 * st.regs r2 < W
      | .loadInd d a => a < R ∧ st.regs a < W ∧ d < R ∧ st.mem (st.regs a) < W
      | .storeInd a v => a < R ∧ v < R ∧ st.regs a < W ∧ st.regs v < W
      | _ => False :=
  rfl

/-- Symbolic execution of a straight-line instruction list. -/
@[expose] def execState : List WordRAM.Instr → WordRAM.State → WordRAM.State
  | [], st => st
  | i :: is, st => execState is (stepState i st)

@[simp] theorem execState_nil (st : WordRAM.State) : execState [] st = st := rfl

@[simp] theorem execState_cons (i : WordRAM.Instr) (is : List WordRAM.Instr)
    (st : WordRAM.State) :
    execState (i :: is) st = execState is (stepState i st) := rfl

/-- Conjunction of word-bound guards across a straight-line instruction list. -/
@[expose] def execGuard (W R : ℕ) :
    List WordRAM.Instr → WordRAM.State → Prop
  | [], _ => True
  | i :: is, st => stepGuard W R i st ∧ execGuard W R is (stepState i st)

@[simp] theorem execGuard_nil (W R : ℕ) (st : WordRAM.State) :
    execGuard W R [] st = True := rfl

@[simp] theorem execGuard_cons (W R : ℕ) (i : WordRAM.Instr)
    (is : List WordRAM.Instr) (st : WordRAM.State) :
    execGuard W R (i :: is) st =
      (stepGuard W R i st ∧ execGuard W R is (stepState i st)) := rfl

/-- Straight-line instruction block execution under `execGuard`. -/
theorem executes_block_of_guard {W : ℕ} {P : WordRAM.Program} :
    ∀ (is : List WordRAM.Instr) (st : WordRAM.State),
      execGuard W P.numRegs is st → Executes W P (.block is) is.length st (execState is st)
  | [], st, _ => executes_block_nil W P st
  | i :: is, st, ⟨hg, hgs⟩ => by
    have hne : i ≠ .halt := by intro heq; subst heq; exact hg
    have hpc1 : (stepState i st).pc = st.pc + 1 := by
      cases i <;> first | exact absurd hg id | rfl
    have hrec := executes_block_of_guard is (stepState i st) hgs
    have hpc2 : (execState (i :: is) st).pc = st.pc + (i :: is).length := by
      have hp := hrec.1
      simp only [execState, Stmt.size, List.length_cons] at hp ⊢
      omega
    exact executes_block_step hne rfl (fun hcode ↦ ⟨stepState i st, by
      have hstep_eq : WordRAM.step? W P st = some (stepState i st) := by
        rw [step?_eq_match, hcode]
        cases i <;> simp [stepGuard] at hg <;> simp [stepState, hg]
      exact ⟨hstep_eq, hpc1, hrec⟩⟩) hpc2

/-- True branch of `Stmt.ifLt`. -/
theorem executes_ifLt_true {W : ℕ} {P : WordRAM.Program} {r1 r2 : ℕ}
    {sThen sElse : Stmt} {k : ℕ} {st st' : WordRAM.State}
    (hr1 : r1 < P.numRegs) (hr2 : r2 < P.numRegs) (hlt : st.regs r1 < st.regs r2)
    (hthen : Executes W P sThen k { st with pc := st.pc + sElse.size + 2 } st') :
    Executes W P (.ifLt r1 r2 sThen sElse) (k + 1) st st' :=
  ⟨by have := hthen.1; dsimp at this; simp [Stmt.size]; omega, fun hsl hW ↦ by
    have hcode0 : P.code[st.pc]? = some (.jumpIfLt r1 r2 (st.pc + sElse.size + 2)) := by
      simpa [Stmt.compile] using hsl 0 (by simp [Stmt.size])
    have hnh : ¬ P.IsHalted st := by simp [WordRAM.Program.isHalted_iff, hcode0]
    have htgtW : st.pc + sElse.size + 2 < W := by simp [Stmt.size] at hW; omega
    have hstep : WordRAM.step? W P st = some { st with pc := st.pc + sElse.size + 2 } := by
      rw [step?_eq_match, hcode0]; simp [hr1, hr2, hlt, htgtW]
    have hslThen : CodeSlice P (st.pc + sElse.size + 2) sThen := by
      rw [Nat.add_assoc]
      exact codeSlice_sub hsl (off := sElse.size + 2) (by simp [Stmt.size]; omega) fun j hj ↦ by
        simp only [Stmt.compile, ← Nat.add_assoc]
        rw [List.getElem?_append_right (by simp [length_compile]; omega)]
        simp only [List.length_cons, List.length_append, length_compile, List.length_nil]
        rw [show sElse.size + 2 + j - (1 + sElse.size) = j + 1 by omega]; rfl
    obtain ⟨t, ht, hr⟩ := hthen.2 hslThen (by simp [Stmt.size] at hW ⊢; omega)
    exact ⟨1 + t, by omega, by
      rw [runSteps_add, WordRAM.runSteps_succ_of_not_isHalted hnh, hstep]
      simpa using hr⟩⟩

/-- False branch of `Stmt.ifLt`. -/
theorem executes_ifLt_false {W : ℕ} {P : WordRAM.Program} {r1 r2 : ℕ}
    {sThen sElse : Stmt} {k : ℕ} {st stMid : WordRAM.State}
    (hr1 : r1 < P.numRegs) (hr2 : r2 < P.numRegs) (hle : st.regs r2 ≤ st.regs r1)
    (helse : Executes W P sElse k { st with pc := st.pc + 1 } stMid) :
    Executes W P (.ifLt r1 r2 sThen sElse) (k + 2) st
      { stMid with pc := st.pc + sThen.size + sElse.size + 2 } :=
  ⟨by simp [Stmt.size]; omega, fun hsl hW ↦ by
    have hcode0 : P.code[st.pc]? = some (.jumpIfLt r1 r2 (st.pc + sElse.size + 2)) := by
      simpa [Stmt.compile] using hsl 0 (by simp [Stmt.size])
    have hnh0 : ¬ P.IsHalted st := by simp [WordRAM.Program.isHalted_iff, hcode0]
    have hstep0 : WordRAM.step? W P st = some { st with pc := st.pc + 1 } := by
      rw [step?_eq_match, hcode0]; simp [hr1, hr2, Nat.not_lt_of_ge hle]
    have hslElse : CodeSlice P (st.pc + 1) sElse :=
      codeSlice_sub hsl (off := 1) (by simp [Stmt.size]; omega) fun j hj ↦ by
        simp only [Stmt.compile, Nat.add_comm 1 j]
        rw [List.getElem?_append_left (by simp [length_compile]; omega)]; rfl
    obtain ⟨t, ht, hr⟩ := helse.2 hslElse (by simp [Stmt.size] at hW ⊢; omega)
    have hcodeJmp : P.code[stMid.pc]? = some (.jump (st.pc + sElse.size + 2 + sThen.size)) := by
      have h1 := hsl (sElse.size + 1) (by simp [Stmt.size]); have hpc := helse.1; dsimp at hpc
      rw [show st.pc + (sElse.size + 1) = stMid.pc by omega] at h1; simp only [Stmt.compile] at h1
      rw [List.getElem?_append_right (by simp [length_compile])] at h1
      simp only [List.length_cons, List.length_append, length_compile, List.length_nil] at h1
      rw [show sElse.size + 1 - (0 + 1 + sElse.size) = 0 by omega] at h1; exact h1
    have hnhMid : ¬ P.IsHalted stMid := by simp [WordRAM.Program.isHalted_iff, hcodeJmp]
    have htgtW : st.pc + sElse.size + 2 + sThen.size < W := by simp [Stmt.size] at hW; omega
    have hstepJmp : WordRAM.step? W P stMid =
        some { stMid with pc := st.pc + sElse.size + 2 + sThen.size } := by
      rw [step?_eq_match, hcodeJmp]; simp [htgtW]
    refine ⟨1 + t + 1, by omega, ?_⟩
    rw [runSteps_add, runSteps_add, WordRAM.runSteps_succ_of_not_isHalted hnh0, hstep0]
    simp only [WordRAM.runSteps_zero, Option.bind_some, hr]
    rw [WordRAM.runSteps_succ_of_not_isHalted hnhMid, hstepJmp]
    simp only [WordRAM.runSteps_zero, Option.bind_some]; congr 1; ext <;> simp; omega⟩

/-- Bounded loop rule for `Stmt.whileLt` with variant `v` and per-iteration step bound `B`. -/
theorem executes_whileLt {W : ℕ} {P : WordRAM.Program} {r1 r2 : ℕ}
    {body : Stmt} {B : ℕ} (hr1 : r1 < P.numRegs) (hr2 : r2 < P.numRegs)
    (Inv : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop)
    (hbase : ∀ regs mem, Inv 0 regs mem → regs r2 ≤ regs r1)
    (hstep : ∀ v (st : WordRAM.State), Inv (v + 1) st.regs st.mem →
      st.regs r1 < st.regs r2 ∧
      ∃ st', Executes W P body B { st with pc := st.pc + 2 } st' ∧ Inv v st'.regs st'.mem) :
    ∀ v (st : WordRAM.State), Inv v st.regs st.mem →
      ∃ st', Inv 0 st'.regs st'.mem ∧ Executes W P (.whileLt r1 r2 body) (v * (B + 2) + 2) st st'
  | 0, st, hinv => by
    refine ⟨{ st with pc := st.pc + (Stmt.whileLt r1 r2 body).size }, hinv, rfl, fun hsl hW ↦ ?_⟩
    have hle := hbase st.regs st.mem hinv
    have hcode0 : P.code[st.pc]? = some (.jumpIfLt r1 r2 (st.pc + 2)) := by
      simpa [Stmt.compile] using hsl 0 (by simp [Stmt.size])
    have hcode1 : P.code[st.pc + 1]? = some (.jump (st.pc + 2 + body.size + 1)) := by
      simpa [Stmt.compile] using hsl 1 (by simp [Stmt.size])
    have hnh0 : ¬ P.IsHalted st := by simp [WordRAM.Program.isHalted_iff, hcode0]
    have hnh1 : ¬ P.IsHalted { st with pc := st.pc + 1 } := by
      simp [WordRAM.Program.isHalted_iff, hcode1]
    have htgtW : st.pc + 2 + body.size + 1 < W := by simp [Stmt.size] at hW; omega
    refine ⟨2, by omega, ?_⟩
    rw [WordRAM.runSteps_succ_of_not_isHalted hnh0,
      show WordRAM.step? W P st = some { st with pc := st.pc + 1 } by
        rw [step?_eq_match, hcode0]; simp [hr1, hr2, Nat.not_lt_of_ge hle]]
    simp only [Option.bind_some, WordRAM.runSteps_succ_of_not_isHalted hnh1,
      show WordRAM.step? W P { st with pc := st.pc + 1 } =
        some { st with pc := st.pc + 2 + body.size + 1 } by
        rw [step?_eq_match, hcode1]; simp [htgtW]]
    simp only [WordRAM.runSteps_zero, Stmt.size_whileLt, Option.some.injEq,
      WordRAM.State.mk.injEq, and_true]
    omega
  | v + 1, st, hinv => by
    obtain ⟨hlt, stMid, hbody, hinv'⟩ := hstep v st hinv
    obtain ⟨stFinal, hinvF, hexecF⟩ :=
      executes_whileLt hr1 hr2 Inv hbase hstep v { stMid with pc := st.pc } hinv'
    refine ⟨stFinal, hinvF, hexecF.1, fun hsl hW ↦ ?_⟩
    have hcode0 : P.code[st.pc]? = some (.jumpIfLt r1 r2 (st.pc + 2)) := by
      simpa [Stmt.compile] using hsl 0 (by simp [Stmt.size])
    have hnh0 : ¬ P.IsHalted st := by simp [WordRAM.Program.isHalted_iff, hcode0]
    have htgt2 : st.pc + 2 < W := by simp [Stmt.size] at hW; omega
    have hslBody : CodeSlice P (st.pc + 2) body :=
      codeSlice_sub hsl (off := 2) (by simp [Stmt.size]; omega) fun j hj ↦ by
        simp only [Stmt.compile]
        rw [List.getElem?_append_left (by simp [length_compile]; omega),
          List.getElem?_append_right (by simp)]
        simp only [List.length_cons, List.length_nil]
        rw [show 2 + j - (0 + 1 + 1) = j by omega]
    obtain ⟨tb, htb, hrb⟩ := hbody.2 hslBody (by simp [Stmt.size] at hW ⊢; omega)
    have hcodeBack : P.code[stMid.pc]? = some (.jump st.pc) := by
      have h1 := hsl (body.size + 2) (by simp [Stmt.size]); have hpcb := hbody.1; dsimp at hpcb
      rw [show st.pc + (body.size + 2) = stMid.pc by omega] at h1; simp only [Stmt.compile] at h1
      rw [List.getElem?_append_right (by simp [length_compile])] at h1
      simp only [List.length_cons, List.length_append, length_compile, List.length_nil] at h1
      rw [show body.size + 2 - (0 + 1 + 1 + body.size) = 0 by omega] at h1; exact h1
    have hnhMid : ¬ P.IsHalted stMid := by simp [WordRAM.Program.isHalted_iff, hcodeBack]
    obtain ⟨tf, htf, hrf⟩ := hexecF.2 hsl hW
    rw [Nat.succ_mul]
    refine ⟨1 + tb + 1 + tf, by omega, ?_⟩
    rw [runSteps_add, runSteps_add, runSteps_add,
      WordRAM.runSteps_succ_of_not_isHalted hnh0,
      show WordRAM.step? W P st = some { st with pc := st.pc + 2 } by
        rw [step?_eq_match, hcode0]; simp [hr1, hr2, hlt, htgt2]]
    simp only [WordRAM.runSteps_zero, Option.bind_some, hrb]
    rw [WordRAM.runSteps_succ_of_not_isHalted hnhMid,
      show WordRAM.step? W P stMid = some { stMid with pc := st.pc } by
        rw [step?_eq_match, hcodeBack]; simp [(by omega : st.pc < W)]]
    simp only [WordRAM.runSteps_zero, Option.bind_some, hrf]

/-- Lift `Executes` on `s` from `initState input` to `WordRAM.Program.OutputsWithin`. -/
theorem toProgram_outputsWithin {W : ℕ} {numRegs : ℕ} {s : Stmt} {input : List ℕ}
    {steps : ℕ} {st' : WordRAM.State}
    (hin : ∀ x ∈ input, x < W) (hlen : input.length ≤ W) (hW : s.size < W)
    (hexec : Executes W (s.toProgram numRegs) s steps (WordRAM.initState input) st') :
    (s.toProgram numRegs).OutputsWithin W input steps st'.mem := by
  let P := s.toProgram numRegs
  have hsl : CodeSlice P (WordRAM.initState input).pc s := fun i hi ↦ by
    simp only [WordRAM.initState_pc, Nat.zero_add, P, Stmt.toProgram]
    rw [List.getElem?_append_left (by rw [length_compile]; exact hi)]
  obtain ⟨t, ht, hrun⟩ := hexec.2 hsl (by simpa using hW)
  have hhalt : P.IsHalted st' := by
    simp only [WordRAM.Program.isHalted_iff, P, Stmt.toProgram, hexec.1,
      WordRAM.initState_pc, Nat.zero_add]
    rw [List.getElem?_append_right (by rw [length_compile]), length_compile, Nat.sub_self]; rfl
  exact ⟨hin, hlen, st', WordRAM.runSteps_mono_of_isHalted ht hrun hhalt, hhalt, rfl⟩

/-! ### 3. Streaming Arch-State Transition and 11-Step Word-RAM Gadget -/

/-- Single-symbol transition `(ℓ, seen) ↦ (ℓ', seen')` of the greedy arch factorisation over
$\Sigma = \{1, \dots, \sigma\}$. -/
@[expose] def archStep (σ : ℕ) (st : ℕ × Finset ℕ) (a : ℕ) : ℕ × Finset ℕ :=
  let seen' := insert a st.2
  if seen'.card = σ then (st.1 + 1, ∅) else (st.1, seen')

/-- Definitional unfolding of `archStep`. -/
theorem archStep_def (σ : ℕ) (st : ℕ × Finset ℕ) (a : ℕ) :
    archStep σ st a =
      let seen' := insert a st.2
      if seen'.card = σ then (st.1 + 1, ∅) else (st.1, seen') :=
  rfl

/-- Left-to-right greedy arch scan returning `(completedArches, activeSeenSet)`. -/
@[expose] def archScan (σ : ℕ) (w : List ℕ) : ℕ × Finset ℕ := w.foldl (archStep σ) (0, ∅)

@[simp] theorem archScan_nil (σ : ℕ) : archScan σ [] = (0, ∅) := rfl

@[simp] theorem archScan_append_singleton (σ : ℕ) (w : List ℕ) (a : ℕ) :
    archScan σ (w ++ [a]) = archStep σ (archScan σ w) a := by simp [archScan]

/-- Number of completed arches in `archScan σ w` is bounded by `w.length`. -/
theorem archScan_fst_le_length (σ : ℕ) (w : List ℕ) : (archScan σ w).1 ≤ w.length := by
  have h : ∀ (l : List ℕ) (s : ℕ × Finset ℕ), (l.foldl (archStep σ) s).1 ≤ s.1 + l.length := by
    intro l; induction l with
    | nil => intro s; simp
    | cons x ys ih =>
      intro s; simp only [List.foldl_cons, List.length_cons]
      have := ih (archStep σ s x)
      dsimp only [archStep] at this ⊢
      split_ifs at this ⊢ <;> omega
  simpa [archScan] using h w (0, ∅)

private lemma rem_toFinset_card_lt {σ : ℕ} {rem : List ℕ}
    (hrem_over : IsWordOver σ rem) (hrem : ¬ IsSigmaUniversal 1 σ rem) : rem.toFinset.card < σ := by
  have hsub : rem.toFinset ⊆ sigmaAlphabet σ := fun x hx ↦ hrem_over x (List.mem_toFinset.mp hx)
  rcases lt_or_eq_of_le ((Finset.card_le_card hsub).trans_eq (card_sigmaAlphabet σ)) with hlt | heq
  · exact hlt
  · exfalso; apply hrem; rw [isSigmaUniversal_one_iff]
    refine ⟨hrem_over, fun x hx ↦ List.mem_toFinset.mp ?_⟩
    rwa [Finset.eq_of_subset_of_card_le hsub (by rw [card_sigmaAlphabet, heq])]

private lemma isSigmaArch_isWordOver {σ : ℕ} {w : List ℕ} (ha : IsSigmaArch σ w) :
    IsWordOver σ w :=
  ha.isWordOver

private lemma isSigmaArch_of_snoc_over {σ : ℕ} (hσ : 1 ≤ σ) {p : List ℕ} {a : ℕ}
    (hp : IsWordOver σ p) (ha : a ∈ sigmaAlphabet σ) (hanot : a ∉ p)
    (hall : ∀ b ∈ sigmaAlphabet σ, b ∈ p ++ [a]) : IsSigmaArch σ (p ++ [a]) := by
  have hpa : IsWordOver σ (p ++ [a]) := isWordOver_append.mpr ⟨hp, by simpa using ha⟩
  obtain ⟨hcat, harch, hrem⟩ := sigmaArchFactorisation_spec hσ hpa
  cases hlist : (sigmaArchFactorisation σ hσ (p ++ [a]) hpa).1 with
  | nil =>
    rw [hlist, List.flatten_nil, List.nil_append] at hcat
    exact absurd (by rw [hcat]; exact isSigmaUniversal_one_iff.mpr ⟨hpa, hall⟩) hrem
  | cons b rest =>
    have hb_arch : IsSigmaArch σ b := harch b (hlist ▸ List.mem_cons_self ..)
    rw [hlist, List.flatten_cons, List.append_assoc] at hcat
    cases ht : rest.flatten ++ (sigmaArchFactorisation σ hσ (p ++ [a]) hpa).2 using
        List.reverseRecOn with
    | nil => rw [ht, List.append_nil] at hcat; exact hcat ▸ hb_arch
    | append_singleton t y =>
      rw [ht, ← List.append_assoc] at hcat
      have hbp : b ++ t = p := List.append_inj_left' hcat (by simp)
      have hb_mem_p : ∀ x ∈ b, x ∈ p := fun x hx ↦ hbp ▸ List.mem_append_left t hx
      have hb_over : IsWordOver σ b := fun x hx ↦ hp x (hb_mem_p x hx)
      have hb1 := ((isSigmaArch_iff_toSigmaWord hb_over).mp hb_arch).1
      exact absurd (hb_mem_p a ((isSigmaUniversal_one_iff.mp
        ((isSigmaUniversal_iff_toSigmaWord hb_over).mpr hb1)).2 a ha)) hanot

/-- `archScan σ w` agrees with `(sigmaArchFactorisation σ hσ w hw)` on arch count and active-arch
symbol set. -/
theorem archScan_eq_sigmaArchFactorisation {σ : ℕ} (hσ : 1 ≤ σ) {w : List ℕ}
    (hw : IsWordOver σ w) :
    archScan σ w =
      ((sigmaArchFactorisation σ hσ w hw).1.length,
        (sigmaArchFactorisation σ hσ w hw).2.toFinset) := by
  have hnot_nil : ¬ IsSigmaUniversal 1 σ [] := fun h1 ↦ by
    have hm := (isSigmaUniversal_one_iff.mp h1).2 1 (mem_sigmaAlphabet_iff.mpr ⟨le_refl 1, hσ⟩)
    simp at hm
  induction w using List.reverseRecOn with
  | nil =>
    simp [sigmaArchFactorisation_unique hσ hw (arches := []) (rem := []) rfl (by simp)
      (isWordOver_nil σ) hnot_nil]
  | append_singleton p a ih =>
    obtain ⟨hp, ha⟩ := isWordOver_append.mp hw
    have ha_mem : a ∈ sigmaAlphabet σ := ha a (List.mem_singleton_self a)
    obtain ⟨hcat, harch, hrem⟩ := sigmaArchFactorisation_spec hσ hp
    set arches := (sigmaArchFactorisation σ hσ p hp).1
    set rem := (sigmaArchFactorisation σ hσ p hp).2
    have hrem_over : IsWordOver σ rem := (isWordOver_append.mp (hcat ▸ hp)).2
    have hcard_lt : rem.toFinset.card < σ := rem_toFinset_card_lt hrem_over hrem
    rw [archScan_append_singleton, ih hp]; dsimp only [archStep]
    have hsub' : insert a rem.toFinset ⊆ sigmaAlphabet σ :=
      Finset.insert_subset_iff.mpr ⟨ha_mem, fun x hx ↦ hrem_over x (List.mem_toFinset.mp hx)⟩
    by_cases hfull : (insert a rem.toFinset).card = σ
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hfull h)]
      have hanot : a ∉ rem := fun hmem ↦ by
        have hmem' : a ∈ rem.toFinset := List.mem_toFinset.mpr hmem
        rw [Finset.insert_eq_of_mem hmem'] at hfull; omega
      have hall : ∀ b ∈ sigmaAlphabet σ, b ∈ rem ++ [a] := fun b hb ↦ by
        rcases Finset.mem_insert.mp ((Finset.eq_of_subset_of_card_le hsub'
          (by rw [card_sigmaAlphabet, hfull])) ▸ hb) with rfl | hb_rem
        · exact List.mem_append.mpr (Or.inr (List.mem_singleton_self b))
        · exact List.mem_append.mpr (Or.inl (List.mem_toFinset.mp hb_rem))
      have harch' : ∀ u ∈ arches ++ [rem ++ [a]], IsSigmaArch σ u := fun u hu ↦ by
        rcases List.mem_append.mp hu with hu1 | hu2
        · exact harch u hu1
        · simp only [List.mem_singleton] at hu2; rw [hu2]
          exact isSigmaArch_of_snoc_over hσ hrem_over ha_mem hanot hall
      simp [sigmaArchFactorisation_unique hσ hw
        (by simp [List.flatten_append, ← List.append_assoc, hcat])
        harch' (isWordOver_nil σ) hnot_nil, arches]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hfull)]
      have hto : (rem ++ [a]).toFinset = insert a rem.toFinset := by ext x; simp
      have hnot1 : ¬ IsSigmaUniversal 1 σ (rem ++ [a]) := fun h1 ↦ by
        apply hfull
        have hsub2 : sigmaAlphabet σ ⊆ (rem ++ [a]).toFinset := fun x hx ↦
          List.mem_toFinset.mpr ((isSigmaUniversal_one_iff.mp h1).2 x hx)
        rw [← hto]
        exact le_antisymm ((Finset.card_le_card (hto ▸ hsub')).trans_eq (card_sigmaAlphabet σ))
          ((card_sigmaAlphabet σ).symm.trans_le (Finset.card_le_card hsub2))
      simp [sigmaArchFactorisation_unique hσ hw (by rw [← List.append_assoc, hcat])
        harch (isWordOver_append.mpr ⟨hrem_over, ha⟩) hnot1, hto, arches, rem]

/-- The active incomplete arch symbol set in `archScan σ p` always has size `< σ`. -/
theorem archScan_card_lt {σ : ℕ} (hσ : 1 ≤ σ) {p : List ℕ} (hp : IsWordOver σ p) :
    (archScan σ p).2.card < σ := by
  rw [archScan_eq_sigmaArchFactorisation hσ hp]
  obtain ⟨hcat, _, hrem⟩ := sigmaArchFactorisation_spec hσ hp
  exact rem_toFinset_card_lt (isWordOver_append.mp (hcat ▸ hp)).2 hrem

/-- Section 4 observation (line 370): if `arches` consists of `i ≤ k` arches over
`{1, ..., σ}` and `u'` is over `{1, ..., σ}`, then `arches.flatten ++ u'` is `k`-subsequence
universal if and only if `u'` is `(k - i)`-subsequence universal. -/
theorem isSigmaUniversal_arches_append_iff {k σ : ℕ} (hσ : 1 ≤ σ)
    {arches : List (List ℕ)} (harch : ∀ a ∈ arches, IsSigmaArch σ a)
    (hi : arches.length ≤ k) {u' : List ℕ} (hu' : IsWordOver σ u') :
    IsSigmaUniversal k σ (arches.flatten ++ u') ↔ IsSigmaUniversal (k - arches.length) σ u' := by
  have hflat_over : IsWordOver σ arches.flatten := by
    clear hi
    induction arches with
    | nil => exact isWordOver_nil σ
    | cons a rest ih =>
      rw [List.flatten_cons, isWordOver_append]
      exact ⟨isSigmaArch_isWordOver (harch a (List.mem_cons_self ..)),
        ih (fun b hb ↦ harch b (List.mem_cons_of_mem _ hb))⟩
  have hcat_over : IsWordOver σ (arches.flatten ++ u') :=
    isWordOver_append.mpr ⟨hflat_over, hu'⟩
  obtain ⟨hcat_u, harch_u, hnot_u⟩ := sigmaArchFactorisation_spec hσ hu'
  have hfac : sigmaArchFactorisation σ hσ (arches.flatten ++ u') hcat_over =
      (arches ++ (sigmaArchFactorisation σ hσ u' hu').1,
        (sigmaArchFactorisation σ hσ u' hu').2) := by
    refine sigmaArchFactorisation_unique hσ hcat_over
      (by simp [List.flatten_append, List.append_assoc, hcat_u])
      (fun a ha ↦ (List.mem_append.mp ha).elim (harch a) (harch_u a))
      (isWordOver_append.mp (hcat_u ▸ hu')).2 hnot_u
  rw [isSigmaUniversal_iff_archCount_ge hσ hcat_over,
    isSigmaUniversal_iff_archCount_ge hσ hu', hfac, List.length_append]
  omega

/-- Section 4 observation (line 371): given `i - 1` complete arches `arches` (`1 ≤ i ≤ k`),
a prefix `p` of the `i`-th arch, and suffix `s'`, `arches.flatten ++ (p ++ s')` is
`k`-subsequence universal if and only if `p ++ s'` is `(k + 1 - i)`-subsequence universal. -/
theorem isSigmaUniversal_archPrefix_partial_append_iff {k i σ : ℕ} (hσ : 1 ≤ σ)
    (hi1 : 1 ≤ i) (hik : i ≤ k) {arches : List (List ℕ)} (hlen : arches.length = i - 1)
    (harch : ∀ a ∈ arches, IsSigmaArch σ a) {p s' : List ℕ}
    (hp : IsWordOver σ p) (hs' : IsWordOver σ s') :
    IsSigmaUniversal k σ (arches.flatten ++ (p ++ s')) ↔
      IsSigmaUniversal (k + 1 - i) σ (p ++ s') := by
  have h := isSigmaUniversal_arches_append_iff hσ harch (by omega : arches.length ≤ k)
    (isWordOver_append.mpr ⟨hp, hs'⟩)
  rwa [(by omega : k - arches.length = k + 1 - i)] at h

/-- Word-RAM statement advancing the greedy arch-scan state `(r18, r19)` and last-seen stamp
table `mem[r16 + 1 .. r16 + σ]` by the symbol in `regs valReg`. -/
@[expose] def archStepStmt (valReg : ℕ) : Stmt :=
  .seq (.block [.add 8 18 4, .add 9 16 valReg, .loadInd 10 9])
    (.ifLt 10 8
      (.seq (.block [.storeInd 9 8, .add 19 19 4])
        (.ifLt 19 2 (.block []) (.block [.add 18 18 4, .loadConst 19 0])))
      (.block []))

/-- Compiled size of `archStepStmt valReg` is 11 instructions. -/
@[simp] theorem archStepStmt_size (valReg : ℕ) : (archStepStmt valReg).size = 11 :=
  rfl

/-- Correctness and 11-step bound for `archStepStmt valReg`. -/
theorem executes_archStep {W : ℕ} {P : WordRAM.Program} (hR : 23 ≤ P.numRegs)
    {σ lastBase valReg : ℕ} (hσ : 1 ≤ σ) (hvReg : valReg < 23)
    (hvNot : valReg ≠ 8 ∧ valReg ≠ 9 ∧ valReg ≠ 10 ∧ valReg ≠ 18 ∧ valReg ≠ 19)
    {p : List ℕ} (hp : IsWordOver σ p) (hlW : lastBase + σ < W)
    (st : WordRAM.State)
    (hr2 : st.regs 2 = σ) (hr4 : st.regs 4 = 1) (hr16 : st.regs 16 = lastBase)
    (hr18 : st.regs 18 = (archScan σ p).1) (hr19 : st.regs 19 = (archScan σ p).2.card)
    (hgenW : st.regs 18 + 2 < W) (ha : st.regs valReg ∈ sigmaAlphabet σ)
    (hseen : ∀ b ∈ sigmaAlphabet σ, st.mem (lastBase + b) = st.regs 18 + 1 ↔ b ∈ (archScan σ p).2)
    (hseen_le : ∀ b ∈ sigmaAlphabet σ, st.mem (lastBase + b) ≤ st.regs 18 + 1) :
    ∃ st', Executes W P (archStepStmt valReg) 11 st st' ∧
      (∀ r, r ≠ 8 ∧ r ≠ 9 ∧ r ≠ 10 ∧ r ≠ 18 ∧ r ≠ 19 → st'.regs r = st.regs r) ∧
      st'.regs 18 = (archScan σ (p ++ [st.regs valReg])).1 ∧
      st'.regs 19 = (archScan σ (p ++ [st.regs valReg])).2.card ∧
      (∀ b ∈ sigmaAlphabet σ,
        st'.mem (lastBase + b) = st'.regs 18 + 1 ↔ b ∈ (archScan σ (p ++ [st.regs valReg])).2) ∧
      (∀ b ∈ sigmaAlphabet σ, st'.mem (lastBase + b) ≤ st'.regs 18 + 1) ∧
      (∀ addr, addr < lastBase + 1 ∨ lastBase + σ < addr → st'.mem addr = st.mem addr) := by
  set a := st.regs valReg; dsimp only [archStepStmt]
  have ha_bounds : 1 ≤ st.regs valReg ∧ st.regs valReg ≤ σ := mem_sigmaAlphabet_iff.mp ha
  have hmem_a_le : st.mem (lastBase + st.regs valReg) ≤ st.regs 18 + 1 := hseen_le a ha
  have hS_lt : (archScan σ p).2.card < σ := archScan_card_lt hσ hp
  let stA := execState [.add 8 18 4, .add 9 16 valReg, .loadInd 10 9] st
  have hpre : Executes W P (.block [.add 8 18 4, .add 9 16 valReg, .loadInd 10 9]) 3 st stA :=
    executes_block_of_guard _ _ (by
      simp only [execGuard_nil, execGuard_cons, stepGuard_def, stepState_def,
        Function.update_self, Function.update_of_ne, ne_eq, Nat.reduceEqDiff,
        not_false_eq_true, hr4, hr16, hvNot.1, and_true]
      repeat' constructor <;> omega)
  have hrA8 : stA.regs 8 = st.regs 18 + 1 := by simp [stA, hr4]
  have hrA9 : stA.regs 9 = lastBase + a := by simp [stA, hr16, hvNot.1]; rfl
  have hrA10 : stA.regs 10 = st.mem (lastBase + a) := by
    simp [stA, hr16, hvNot.1]; rfl
  have hrA_other : ∀ r, r ≠ 8 ∧ r ≠ 9 ∧ r ≠ 10 → stA.regs r = st.regs r := fun r h ↦ by
    simp [stA, h.1, h.2.1, h.2.2]
  by_cases h_in : a ∈ (archScan σ p).2
  · have hmem_eq := (hseen a ha).mpr h_in
    refine ⟨_, (executes_seq hpre (executes_ifLt_false (by omega) (by omega)
      (by omega) (executes_block_nil _ _ _))).mono_steps (by omega), ?_⟩
    simp only [archScan_append_singleton, archStep, Finset.insert_eq_of_mem h_in,
      Nat.ne_of_lt hS_lt, ↓reduceIte, stA, execState_nil, execState_cons, stepState_def]
    exact ⟨fun r h ↦ hrA_other r ⟨h.1, h.2.1, h.2.2.1⟩, hr18, hr19, hseen, hseen_le,
      fun _ _ ↦ trivial⟩
  · have hmem_lt : st.mem (lastBase + a) < st.regs 18 + 1 := by
      have := hseen_le a ha; have : st.mem (lastBase + a) ≠ st.regs 18 + 1 :=
        fun h ↦ h_in ((hseen a ha).mp h); omega
    have hins_card := Finset.card_insert_of_notMem h_in
    let stT1 := { stA with pc := stA.pc + 2 }
    let stB1 := execState [.storeInd 9 8, .add 19 19 4] stT1
    have hB1 : Executes W P (.block [.storeInd 9 8, .add 19 19 4]) 2 stT1 stB1 :=
      executes_block_of_guard _ _ (by
        dsimp only [stT1]
        simp only [execGuard_nil, execGuard_cons, stepGuard_def, stepState_def, hrA8, hrA9,
          hrA_other 19 (by decide), hrA_other 4 (by decide), hr19, hr4, and_true]
        repeat' constructor <;> omega)
    have hrB1_19 : stB1.regs 19 = st.regs 19 + 1 := by
      simp [stB1, stT1, hrA_other 19 (by decide), hrA_other 4 (by decide), hr19, hr4]
    have hrB1_18 : stB1.regs 18 = st.regs 18 := by
      simp [stB1, stT1, hrA_other 18 (by decide)]
    have hrB1_4 : stB1.regs 4 = 1 := by
      simp [stB1, stT1, hrA_other 4 (by decide), hr4]
    have hrB1_2 : stB1.regs 2 = σ := by
      simp [stB1, stT1, hrA_other 2 (by decide), hr2]
    have hrB1_other : ∀ r, r ≠ 19 → stB1.regs r = stA.regs r := fun r hr ↦ by
      simp [stB1, stT1, hr]
    have hmB1 : stB1.mem = Function.update st.mem (lastBase + a) (st.regs 18 + 1) := by
      simp [stB1, stT1, hrA8, hrA9]; rfl
    by_cases hfull : (archScan σ p).2.card + 1 < σ
    · refine ⟨_, (executes_seq hpre (executes_ifLt_true (by omega) (by omega)
        (by omega) (executes_seq hB1 (executes_ifLt_true (by omega) (by omega)
          (by rw [hrB1_19, hrB1_2, hr19]; exact hfull)
          (executes_block_nil _ _ _))))).mono_steps (by omega), ?_⟩
      simp only [archScan_append_singleton, archStep, hins_card, Nat.ne_of_lt hfull, ↓reduceIte,
        Finset.mem_insert]
      refine ⟨fun r h ↦ (hrB1_other r h.2.2.2.2).trans (hrA_other r ⟨h.1, h.2.1, h.2.2.1⟩),
        by rw [hrB1_18, hr18], by rw [hrB1_19, hr19], fun b hb ↦ ?_, fun b hb ↦ ?_,
        fun addr haddr ↦ ?_⟩
      · rw [hmB1, hrB1_18]
        by_cases hba : lastBase + b = lastBase + a
        · have heq : b = a := by omega
          subst heq; simp [Function.update_self]
        · rw [Function.update_of_ne hba, hseen b hb]
          exact ⟨Or.inr, fun h ↦ h.resolve_left (fun h' ↦ hba (by omega))⟩
      · rw [hmB1, hrB1_18]
        by_cases hba : lastBase + b = lastBase + a
        · rw [hba, Function.update_self]
        · rw [Function.update_of_ne hba]; exact hseen_le b hb
      · rw [hmB1, Function.update_of_ne (by omega)]
    · have heq_σ : (archScan σ p).2.card + 1 = σ := by omega
      let stT2 := { stB1 with pc := stB1.pc + 1 }
      refine ⟨_, (executes_seq hpre (executes_ifLt_true (by omega) (by omega)
        (by omega) (executes_seq hB1 (executes_ifLt_false (by omega) (by omega)
          (by rw [hrB1_19, hrB1_2, hr19]; omega)
          (executes_block_of_guard [.add 18 18 4, .loadConst 19 0] stT2 (by
            dsimp only [stT2]
            simp only [execGuard_nil, execGuard_cons, stepGuard_def, stepState_def,
              hrB1_18, hrB1_4, and_true]
            repeat' constructor <;> omega)))))).mono_steps (by simp), ?_⟩
      simp only [archScan_append_singleton, archStep, hins_card, heq_σ, ↓reduceIte,
        Finset.notMem_empty, Finset.card_empty]
      have h18_end : (execState [.add 18 18 4, .loadConst 19 0] stT2).regs 18 =
          st.regs 18 + 1 := by
        simp [stT2, hrB1_18, hrB1_4]
      have h19_end : (execState [.add 18 18 4, .loadConst 19 0] stT2).regs 19 = 0 := by
        simp [stT2]
      have hother_end : ∀ r, r ≠ 18 ∧ r ≠ 19 →
          (execState [.add 18 18 4, .loadConst 19 0] stT2).regs r = stB1.regs r := fun r hr ↦ by
        simp [stT2, hr.1, hr.2]
      have hmem_end : (execState [.add 18 18 4, .loadConst 19 0] stT2).mem =
          Function.update st.mem (lastBase + a) (st.regs 18 + 1) := by
        simp [stT2, hmB1]
      refine ⟨fun r h ↦ (hother_end r ⟨h.2.2.2.1, h.2.2.2.2⟩).trans
          ((hrB1_other r h.2.2.2.2).trans (hrA_other r ⟨h.1, h.2.1, h.2.2.1⟩)),
        by rw [h18_end, hr18], by rw [h19_end], fun b hb ↦ ?_, fun b hb ↦ ?_,
        fun addr haddr ↦ ?_⟩
      · rw [h18_end, hmem_end]
        by_cases hba : lastBase + b = lastBase + a
        · rw [hba, Function.update_self]; simp
        · rw [Function.update_of_ne hba]; have := hseen_le b hb; simp; omega
      · rw [h18_end, hmem_end]
        by_cases hba : lastBase + b = lastBase + a
        · rw [hba, Function.update_self]; omega
        · rw [Function.update_of_ne hba]; have := hseen_le b hb; omega
      · have hne_addr : addr ≠ lastBase + a := by
          change addr ≠ lastBase + st.regs valReg; omega
        rw [hmem_end, Function.update_of_ne hne_addr]

/-- Memory lookup for `[n, σ] ++ w` at offset `2 + i` (`i < n`). -/
theorem initState_word_mem {n σ : ℕ} {w : List ℕ} (hw_len : w.length = n)
    {i : ℕ} (hi : i < n) :
    (WordRAM.initState ([n, σ] ++ w)).mem (2 + i) = w[i]'(by rw [hw_len]; exact hi) := by
  rw [WordRAM.initState_mem_of_lt (by simp [hw_len]; omega)]; simp [Nat.add_comm 2 i]

/-- Input words `[n, σ] ++ w` are bounded by `W` whenever `n < W` and `σ < W`. -/
theorem wordInput_lt_W {n σ W : ℕ} {w : List ℕ} (hw : IsWordOver σ w)
    (hnW : n < W) (hσW : σ < W) : ∀ x ∈ ([n, σ] ++ w), x < W := by
  intro x hx; simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
  rcases hx with (rfl | rfl) | hxw
  · exact hnW
  · exact hσW
  · have := (mem_sigmaAlphabet_iff.mp (hw x hxw)).2; omega

end Papers.arxiv_2304_04583
