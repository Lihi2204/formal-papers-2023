module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luís Cruz-Filipe, Fabrizio Montesi, "Now It
   Compiles! Certified Automatic Repair of Uncompilable Protocols", arXiv:2302.14622,
   https://arxiv.org/abs/2302.14622. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.PartrecBasis

/-!
# Relocatable Register Machine for Kleene Partial Recursive Functions

This module provides a self-contained relocatable register machine with only four primitive
instructions (`zero`, `copy`, `inc`, `jeq` on distinct registers) and compiles every partial
recursive function `f : List.Vector ℕ m →. ℕ` (`Partrec f`, via `Nat.Partrec'`) into a
well-formed register program. It serves as the clean intermediate representation for proving
Turing completeness of Core Choreographies and Stateful Processes in `TuringCompleteness.lean`.

## Main definitions

- `RMInstr`, `RMProg`: instructions and relocatable register-machine programs (exit at
  `pc = prog.length`).
- `rmStep`, `rmRun`, `RMExits`, `RMDiverges`: deterministic step/run semantics.
- `ValidIO`, `RMComputes`: specification of a register program computing a partial function
  while preserving non-output registers below `fresh`.

## Main results

- `rmRun_embed`: general program-relocation lemma for embedded subprograms.
- `rm_compile_primrec'`, `rm_compile_partrec'`, `rm_compile_partrec`: compilation of every
  primitive recursive and partial recursive function into a well-formed register program.
-/

public section

namespace Papers.arxiv_2302_14622

/-! ## Instructions, Programs, and Semantics -/

/-- Register-machine instructions with explicit jump targets (using `prog.length` as exit). -/
inductive RMInstr : Type where
  /-- Set register `r` to `0` and jump to `next`. -/
  | zero (r next : ℕ)
  /-- Copy register `src` to distinct register `dst` and jump to `next`. -/
  | copy (src dst next : ℕ)
  /-- Increment register `r` by `1` and jump to `next`. -/
  | inc (r next : ℕ)
  /-- If `mem r₁ = mem r₂` (for `r₁ ≠ r₂`), jump to `nextEq`, else jump to `nextNe`. -/
  | jeq (r₁ r₂ nextEq nextNe : ℕ)
  deriving DecidableEq, Repr

/-- A relocatable register program is a finite list of instructions exiting at `prog.length`. -/
abbrev RMProg := List RMInstr

/-- Shifts all jump targets in an instruction by `off`. -/
@[expose]
def RMInstr.shift (off : ℕ) : RMInstr → RMInstr
  | .zero r next => .zero r (off + next)
  | .copy src dst next => .copy src dst (off + next)
  | .inc r next => .inc r (off + next)
  | .jeq r₁ r₂ n₁ n₂ => .jeq r₁ r₂ (off + n₁) (off + n₂)

/-- Shifts all jump targets in a program by `off`. -/
@[expose]
def RMProg.shift (off : ℕ) (prog : RMProg) : RMProg :=
  prog.map (RMInstr.shift off)

/-- Well-formedness of an instruction using registers `< R` and jump targets `≤ L`. -/
@[expose]
def RMInstr.WF (R L : ℕ) : RMInstr → Prop
  | .zero r next => r < R ∧ next ≤ L
  | .copy src dst next => src < R ∧ dst < R ∧ src ≠ dst ∧ next ≤ L
  | .inc r next => r < R ∧ next ≤ L
  | .jeq r₁ r₂ n₁ n₂ => r₁ < R ∧ r₂ < R ∧ r₁ ≠ r₂ ∧ n₁ ≤ L ∧ n₂ ≤ L

/-- Well-formedness of a register program using registers `< R`. -/
@[expose]
def RMProg.WF (R : ℕ) (prog : RMProg) : Prop :=
  ∀ instr ∈ prog, instr.WF R prog.length

/-- Monotonicity of instruction well-formedness in `(R, L)`. -/
theorem RMInstr.wf_mono {instr : RMInstr} {R₁ R₂ L₁ L₂ : ℕ}
    (hR : R₁ ≤ R₂) (hL : L₁ ≤ L₂) (h : instr.WF R₁ L₁) : instr.WF R₂ L₂ := by
  cases instr with
  | zero r next => exact ⟨lt_of_lt_of_le h.1 hR, le_trans h.2 hL⟩
  | copy s d next => exact ⟨lt_of_lt_of_le h.1 hR, lt_of_lt_of_le h.2.1 hR, h.2.2.1,
      le_trans h.2.2.2 hL⟩
  | inc r next => exact ⟨lt_of_lt_of_le h.1 hR, le_trans h.2 hL⟩
  | jeq r₁ r₂ n₁ n₂ =>
    exact ⟨lt_of_lt_of_le h.1 hR, lt_of_lt_of_le h.2.1 hR, h.2.2.1,
      le_trans h.2.2.2.1 hL, le_trans h.2.2.2.2 hL⟩

/-- Shifting an instruction shifts its jump-target bound by `off`. -/
theorem RMInstr.wf_shift {instr : RMInstr} {R L off : ℕ}
    (h : instr.WF R L) : (instr.shift off).WF R (off + L) := by
  cases instr with
  | zero r next => exact ⟨h.1, Nat.add_le_add_left h.2 off⟩
  | copy s d next => exact ⟨h.1, h.2.1, h.2.2.1, Nat.add_le_add_left h.2.2.2 off⟩
  | inc r next => exact ⟨h.1, Nat.add_le_add_left h.2 off⟩
  | jeq r₁ r₂ n₁ n₂ =>
    exact ⟨h.1, h.2.1, h.2.2.1, Nat.add_le_add_left h.2.2.2.1 off,
      Nat.add_le_add_left h.2.2.2.2 off⟩

/-- Monotonicity of program well-formedness in the register bound `R`. -/
theorem RMProg.wf_mono {prog : RMProg} {R₁ R₂ : ℕ} (hR : R₁ ≤ R₂) (h : RMProg.WF R₁ prog) :
    RMProg.WF R₂ prog :=
  fun instr hi => RMInstr.wf_mono hR (le_refl _) (h instr hi)

/-- Single deterministic step of a register program. -/
@[expose]
def rmStep (prog : RMProg) (pc : ℕ) (mem : ℕ → ℕ) : Option (ℕ × (ℕ → ℕ)) :=
  match prog[pc]? with
  | none => none
  | some (.zero r next) => some (next, Function.update mem r 0)
  | some (.copy src dst next) => some (next, Function.update mem dst (mem src))
  | some (.inc r next) => some (next, Function.update mem r (mem r + 1))
  | some (.jeq r₁ r₂ n₁ n₂) => some (if mem r₁ = mem r₂ then n₁ else n₂, mem)

/-- `rmStep` on a `zero` instruction at index `pc`. -/
theorem rmStep_of_zero {prog : RMProg} {pc r next : ℕ} {mem : ℕ → ℕ}
    (hget : prog[pc]? = some (.zero r next)) :
    rmStep prog pc mem = some (next, Function.update mem r 0) := by
  simp [rmStep, hget]

/-- `rmStep` on a `copy` instruction at index `pc`. -/
theorem rmStep_of_copy {prog : RMProg} {pc src dst next : ℕ} {mem : ℕ → ℕ}
    (hget : prog[pc]? = some (.copy src dst next)) :
    rmStep prog pc mem = some (next, Function.update mem dst (mem src)) := by
  simp [rmStep, hget]

/-- `rmStep` on an `inc` instruction at index `pc`. -/
theorem rmStep_of_inc {prog : RMProg} {pc r next : ℕ} {mem : ℕ → ℕ}
    (hget : prog[pc]? = some (.inc r next)) :
    rmStep prog pc mem = some (next, Function.update mem r (mem r + 1)) := by
  simp [rmStep, hget]

/-- `rmStep` on a `jeq` instruction at index `pc`. -/
theorem rmStep_of_jeq {prog : RMProg} {pc r₁ r₂ n₁ n₂ : ℕ} {mem : ℕ → ℕ}
    (hget : prog[pc]? = some (.jeq r₁ r₂ n₁ n₂)) :
    rmStep prog pc mem = some (if mem r₁ = mem r₂ then n₁ else n₂, mem) := by
  simp [rmStep, hget]

/-- Multi-step execution of a register program for `k` steps. -/
@[expose]
def rmRun (prog : RMProg) : ℕ → ℕ → (ℕ → ℕ) → Option (ℕ × (ℕ → ℕ))
  | 0, pc, mem => some (pc, mem)
  | k + 1, pc, mem => (rmStep prog pc mem).bind fun p => rmRun prog k p.1 p.2

/-- Zero-step execution of `rmRun` leaves `(pc, mem)` unchanged. -/
theorem rmRun_zero (prog : RMProg) (pc : ℕ) (mem : ℕ → ℕ) :
    rmRun prog 0 pc mem = some (pc, mem) := rfl

/-- One-step unfolding of `rmRun` on `k + 1`. -/
theorem rmRun_succ (prog : RMProg) (k pc : ℕ) (mem : ℕ → ℕ) :
    rmRun prog (k + 1) pc mem = (rmStep prog pc mem).bind fun p => rmRun prog k p.1 p.2 := rfl

/-- A register program exits normally from `mem` with final memory `mem'`. -/
@[expose]
def RMExits (prog : RMProg) (mem mem' : ℕ → ℕ) : Prop :=
  ∃ k, rmRun prog k 0 mem = some (prog.length, mem')

/-- A register program diverges from `mem`, remaining inside `[0, prog.length)` forever. -/
@[expose]
def RMDiverges (prog : RMProg) (mem : ℕ → ℕ) : Prop :=
  ∀ k, ∃ pc < prog.length, ∃ mem', rmRun prog k 0 mem = some (pc, mem')

/-- Composition of `rmRun` over sums of step counts. -/
theorem rmRun_add (prog : RMProg) (k₁ k₂ pc : ℕ) (mem : ℕ → ℕ) :
    rmRun prog (k₁ + k₂) pc mem =
      (rmRun prog k₁ pc mem).bind fun p => rmRun prog k₂ p.1 p.2 := by
  induction k₁ generalizing pc mem with
  | zero => simp [rmRun]
  | succ k₁ ih =>
    rw [Nat.succ_add]
    simp only [rmRun]
    cases hs : rmStep prog pc mem with
    | none => rfl
    | some p => exact ih p.1 p.2

/-- If `rmRun prog (k₁ + k₂) pc mem = some res`, then `rmRun prog k₁ pc mem` also succeeds. -/
theorem rmRun_prefix_some {prog : RMProg} {k₁ k₂ pc : ℕ} {mem : ℕ → ℕ} {res : ℕ × (ℕ → ℕ)}
    (h : rmRun prog (k₁ + k₂) pc mem = some res) :
    ∃ p, rmRun prog k₁ pc mem = some p ∧ rmRun prog k₂ p.1 p.2 = some res := by
  rw [rmRun_add] at h
  cases h₁ : rmRun prog k₁ pc mem with
  | none => rw [h₁] at h; cases h
  | some p => rw [h₁] at h; exact ⟨p, rfl, h⟩

/-- Any step that succeeds requires `pc < prog.length`. -/
theorem lt_length_of_rmStep_some {prog : RMProg} {pc : ℕ} {mem : ℕ → ℕ} {res : ℕ × (ℕ → ℕ)}
    (h : rmStep prog pc mem = some res) : pc < prog.length := by
  unfold rmStep at h
  cases hg : prog[pc]? with
  | none => rw [hg] at h; cases h
  | some instr => exact (List.getElem?_eq_some_iff.1 hg).1

/-- General relocation lemma: if `prog` embeds `sub.shift off` starting at index `off`, then
any `k`-step run of `sub` lifts to a `k`-step run of `prog` shifted by `off`. -/
theorem rmRun_embed {prog sub : RMProg} {off k pc pc' : ℕ} {mem mem' : ℕ → ℕ}
    (hemb : ∀ j < sub.length, prog[off + j]? = (sub[j]?).map (RMInstr.shift off))
    (hrun : rmRun sub k pc mem = some (pc', mem')) :
    rmRun prog k (off + pc) mem = some (off + pc', mem') := by
  induction k generalizing pc mem with
  | zero =>
    simp only [rmRun, Option.some.injEq, Prod.mk.injEq] at hrun ⊢
    exact ⟨congrArg (off + ·) hrun.1, hrun.2⟩
  | succ k ih =>
    simp only [rmRun] at hrun ⊢
    cases hs : rmStep sub pc mem with
    | none => rw [hs] at hrun; cases hrun
    | some p =>
      rw [hs] at hrun
      have hlt : pc < sub.length := lt_length_of_rmStep_some hs
      have hget : prog[off + pc]? = (sub[pc]?).map (RMInstr.shift off) := hemb pc hlt
      have hs' : rmStep prog (off + pc) mem = some (off + p.1, p.2) := by
        unfold rmStep at hs ⊢
        rw [hget]
        cases hg : sub[pc]? with
        | none => rw [hg] at hs; cases hs
        | some instr =>
          rw [hg] at hs
          cases instr with
          | zero r next => cases hs; rfl
          | copy s d next => cases hs; rfl
          | inc r next => cases hs; rfl
          | jeq r₁ r₂ n₁ n₂ =>
            cases hs
            simp only [Option.map_some, RMInstr.shift]
            split_ifs <;> rfl
      rw [hs']
      exact ih hrun

/-- Sequential composition of two relocatable register programs. -/
@[expose]
def RMProg.seq (prog₁ prog₂ : RMProg) : RMProg :=
  prog₁ ++ RMProg.shift prog₁.length prog₂

/-- Length of sequential composition. -/
@[simp]
theorem RMProg.length_seq (prog₁ prog₂ : RMProg) :
    (RMProg.seq prog₁ prog₂).length = prog₁.length + prog₂.length := by
  simp [RMProg.seq, RMProg.shift]

/-- Sequential composition preserves well-formedness. -/
theorem RMProg.wf_seq {prog₁ prog₂ : RMProg} {R : ℕ}
    (h₁ : RMProg.WF R prog₁) (h₂ : RMProg.WF R prog₂) : RMProg.WF R (RMProg.seq prog₁ prog₂) := by
  intro instr hi
  rw [RMProg.length_seq]
  simp only [RMProg.seq, RMProg.shift, List.mem_append, List.mem_map] at hi
  rcases hi with h | ⟨i₂, hi₂, rfl⟩
  · exact RMInstr.wf_mono (le_refl _) (Nat.le_add_right _ _) (h₁ instr h)
  · exact RMInstr.wf_shift (h₂ i₂ hi₂)

private theorem embed_seq_left (prog₁ prog₂ : RMProg) :
    ∀ j < prog₁.length, (prog₁.seq prog₂)[0 + j]? = (prog₁[j]?).map (RMInstr.shift 0) := by
  intro j hj
  simp only [Nat.zero_add, RMProg.seq, List.getElem?_append_left hj]
  cases hg : prog₁[j]? with
  | none => rfl
  | some instr =>
    cases instr <;> simp [RMInstr.shift]

private theorem embed_seq_right (prog₁ prog₂ : RMProg) :
    ∀ j < prog₂.length,
      (prog₁.seq prog₂)[prog₁.length + j]? = (prog₂[j]?).map (RMInstr.shift prog₁.length) := by
  intro j hj
  simp only [RMProg.seq, RMProg.shift, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getElem?_map]

/-- Sequential composition of two exiting runs. -/
theorem rmExits_seq {prog₁ prog₂ : RMProg} {mem mem₁ mem₂ : ℕ → ℕ}
    (h₁ : RMExits prog₁ mem mem₁) (h₂ : RMExits prog₂ mem₁ mem₂) :
    RMExits (prog₁.seq prog₂) mem mem₂ := by
  obtain ⟨k₁, hk₁⟩ := h₁
  obtain ⟨k₂, hk₂⟩ := h₂
  refine ⟨k₁ + k₂, ?_⟩
  rw [rmRun_add]
  have hr₁ := rmRun_embed (embed_seq_left prog₁ prog₂) hk₁
  have hr₂ := rmRun_embed (embed_seq_right prog₁ prog₂) hk₂
  simp only [Nat.zero_add] at hr₁
  rw [hr₁, Option.bind_some, RMProg.length_seq]
  exact hr₂

/-- If `prog₁` diverges, then `prog₁.seq prog₂` diverges. -/
theorem rmDiverges_seq_left {prog₁ prog₂ : RMProg} {mem : ℕ → ℕ}
    (h₁ : RMDiverges prog₁ mem) : RMDiverges (prog₁.seq prog₂) mem := by
  intro k
  obtain ⟨pc, hlt, mem', hk⟩ := h₁ k
  have hr := rmRun_embed (embed_seq_left prog₁ prog₂) hk
  simp only [Nat.zero_add] at hr
  exact ⟨pc, by rw [RMProg.length_seq]; omega, mem', hr⟩

/-- If `prog₁` exits to `mem₁` and `prog₂` diverges from `mem₁`, then `prog₁.seq prog₂`
diverges. -/
theorem rmDiverges_seq_right {prog₁ prog₂ : RMProg} {mem mem₁ : ℕ → ℕ}
    (h₁ : RMExits prog₁ mem mem₁) (h₂ : RMDiverges prog₂ mem₁) :
    RMDiverges (prog₁.seq prog₂) mem := by
  obtain ⟨k₁, hk₁⟩ := h₁
  intro k
  by_cases hlt : k < k₁
  · have hsum : k + (k₁ - k) = k₁ := by omega
    rw [← hsum] at hk₁
    obtain ⟨⟨pc, mem'⟩, hpre, hrem⟩ := rmRun_prefix_some hk₁
    have hpos : 0 < k₁ - k := by omega
    have hpc : pc < prog₁.length := by
      cases hd : k₁ - k with
      | zero => omega
      | succ d =>
        rw [hd] at hrem
        simp only [rmRun] at hrem
        cases hs : rmStep prog₁ pc mem' with
        | none => rw [hs] at hrem; cases hrem
        | some _ => exact lt_length_of_rmStep_some hs
    have hr := rmRun_embed (embed_seq_left prog₁ prog₂) hpre
    simp only [Nat.zero_add] at hr
    exact ⟨pc, by rw [RMProg.length_seq]; omega, mem', hr⟩
  · have hsum : k₁ + (k - k₁) = k := by omega
    rw [← hsum, rmRun_add]
    have hr₁ := rmRun_embed (embed_seq_left prog₁ prog₂) hk₁
    simp only [Nat.zero_add] at hr₁
    obtain ⟨pc₂, hpc₂, mem', hk₂⟩ := h₂ (k - k₁)
    have hr₂ := rmRun_embed (embed_seq_right prog₁ prog₂) hk₂
    rw [hr₁, Option.bind_some]
    exact ⟨prog₁.length + pc₂, by rw [RMProg.length_seq]; omega, mem', hr₂⟩

/-! ## Compilation Specification and `Nat.Primrec'` / `Nat.Partrec'` Compiler -/

/-- Valid register allocation for compiling an `m`-ary function: pairwise-distinct inputs
below `fresh`, output below `fresh` and disjoint from all inputs. -/
@[expose]
def ValidIO {m : ℕ} (ins : List.Vector ℕ m) (out fresh : ℕ) : Prop :=
  (∀ i j : Fin m, i ≠ j → ins.get i ≠ ins.get j) ∧
  (∀ i : Fin m, ins.get i < fresh) ∧
  (∀ i : Fin m, ins.get i ≠ out) ∧
  out < fresh

/-- Specification that register program `prog` (with `< R` registers) computes `f` on input
registers `ins` into output register `out`, preserving all other registers `< fresh`. -/
@[expose]
def RMComputes {m : ℕ} (prog : RMProg) (R : ℕ) (f : List.Vector ℕ m →. ℕ)
    (ins : List.Vector ℕ m) (out fresh : ℕ) : Prop :=
  prog.WF R ∧ fresh ≤ R ∧
  ∀ (mem : ℕ → ℕ) (args : List.Vector ℕ m),
    (∀ i : Fin m, mem (ins.get i) = args.get i) →
    (∀ n, n ∈ f args →
      ∃ mem', RMExits prog mem mem' ∧ mem' out = n ∧
        ∀ r < fresh, r ≠ out → mem' r = mem r) ∧
    (¬ (f args).Dom → RMDiverges prog mem)

private theorem rm_compile_zero {ins : List.Vector ℕ 0} {out fresh : ℕ}
    (hio : ValidIO ins out fresh) :
    ∃ prog R, RMComputes prog R (fun _ => Part.some 0) ins out fresh := by
  refine ⟨[.zero out 1], fresh, ?_, le_refl _, ?_⟩
  · intro instr hi
    simp only [List.mem_singleton] at hi; subst hi
    exact ⟨hio.2.2.2, le_refl _⟩
  · intro mem args _
    refine ⟨fun n hn => ?_, fun hnd => False.elim (hnd trivial)⟩
    rw [Part.mem_some_iff] at hn; subst hn
    refine ⟨Function.update mem out 0, ⟨1, by simp [rmRun, rmStep]⟩, by simp, ?_⟩
    intro r _ hne
    exact Function.update_of_ne hne 0 mem

private theorem mem_mOfFn_part {α : Type*} :
    ∀ {n : ℕ} {f : Fin n → Part α} {v : List.Vector α n},
      v ∈ List.Vector.mOfFn f ↔ ∀ i : Fin n, v.get i ∈ f i
  | 0, _, v => by
    constructor
    · intro _ i; exact i.elim0
    · intro _
      have hv : v = List.Vector.nil := Subsingleton.elim _ _
      subst hv
      simp [List.Vector.mOfFn, pure]
  | _ + 1, _, v => by
    simp only [List.Vector.mOfFn, Part.bind_eq_bind, Part.pure_eq_some, Part.mem_bind_iff,
      Part.mem_some_iff]
    constructor
    · rintro ⟨a, ha, u, hu, rfl⟩ i
      refine Fin.cases ?_ (fun i' => ?_) i
      · simpa using ha
      · simpa using (mem_mOfFn_part.1 hu) i'
    · intro hall
      refine ⟨v.head, ?_, v.tail, mem_mOfFn_part.2 (fun i' => ?_),
        (List.Vector.cons_head_tail v).symm⟩
      · simpa [List.Vector.get_zero] using hall 0
      · simpa [List.Vector.get_tail_succ] using hall i'.succ

private theorem dom_mOfFn_part {α : Type*} {n : ℕ} {f : Fin n → Part α} :
    (List.Vector.mOfFn f).Dom ↔ ∀ i : Fin n, (f i).Dom := by
  constructor
  · intro h i
    obtain ⟨v, hv⟩ := Part.dom_iff_mem.1 h
    exact Part.dom_iff_mem.2 ⟨v.get i, mem_mOfFn_part.1 hv i⟩
  · intro hall
    refine Part.dom_iff_mem.2 ⟨List.Vector.ofFn (fun i => (f i).get (hall i)), ?_⟩
    exact mem_mOfFn_part.2 (fun i => by simp [Part.get_mem])

private theorem rm_compile_succ {ins : List.Vector ℕ 1} {out fresh : ℕ}
    (hio : ValidIO ins out fresh) :
    ∃ prog R, RMComputes prog R (fun v => Part.some (v.head + 1)) ins out fresh := by
  refine ⟨[.copy (ins.get 0) out 1, .inc out 2], fresh, ?_, le_refl _, ?_⟩
  · intro instr hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact ⟨hio.2.1 0, hio.2.2.2, hio.2.2.1 0, by simp⟩
    · exact ⟨hio.2.2.2, le_refl _⟩
  · intro mem args hargs
    refine ⟨fun n hn => ?_, fun hnd => False.elim (hnd trivial)⟩
    rw [Part.mem_some_iff] at hn; subst hn
    have h0 : mem (ins.get 0) = args.head := by
      have := hargs 0
      simpa [List.Vector.get_zero] using this
    refine ⟨Function.update (Function.update mem out (mem (ins.get 0))) out
      (Function.update mem out (mem (ins.get 0)) out + 1),
      ⟨2, by simp [rmRun, rmStep]⟩, ?_, ?_⟩
    · rw [Function.update_self, Function.update_self, h0]
    · intro r _ hne
      simp [Function.update_of_ne hne]

private theorem rm_compile_get {m : ℕ} (i : Fin m) {ins : List.Vector ℕ m} {out fresh : ℕ}
    (hio : ValidIO ins out fresh) :
    ∃ prog R, RMComputes prog R (fun v => Part.some (v.get i)) ins out fresh := by
  refine ⟨[.copy (ins.get i) out 1], fresh, ?_, le_refl _, ?_⟩
  · intro instr hi
    simp only [List.mem_singleton] at hi; subst hi
    exact ⟨hio.2.1 i, hio.2.2.2, hio.2.2.1 i, le_refl _⟩
  · intro mem args hargs
    refine ⟨fun n hn => ?_, fun hnd => False.elim (hnd trivial)⟩
    rw [Part.mem_some_iff] at hn; subst hn
    refine ⟨Function.update mem out (mem (ins.get i)), ⟨1, by simp [rmRun, rmStep]⟩,
      by simp [hargs i], ?_⟩
    intro r _ hne
    exact Function.update_of_ne hne _ mem

/-- Helper compiling a finite prefix `0 .. k - 1` of partial functions `g : Fin n → ...` into
fresh registers `fresh + 0 .. fresh + (k - 1)`. -/
private theorem rm_compile_vec_prefix {m n : ℕ} (g : Fin n → List.Vector ℕ m →. ℕ)
    (ins : List.Vector ℕ m) (fresh : ℕ)
    (hins_lt : ∀ i : Fin m, ins.get i < fresh)
    (hcomp : ∀ i : Fin n, ∃ prog R, RMComputes prog R (g i) ins (fresh + i.val) (fresh + n)) :
    ∀ k, k ≤ n → ∃ prog R,
      RMProg.WF R prog ∧ fresh + n ≤ R ∧
      ∀ (mem : ℕ → ℕ) (args : List.Vector ℕ m),
        (∀ i : Fin m, mem (ins.get i) = args.get i) →
        ((∀ (j : Fin n), j.val < k → (g j args).Dom) →
          ∃ mem', RMExits prog mem mem' ∧
            (∀ (j : Fin n), j.val < k →
              ∀ w, w ∈ g j args → mem' (fresh + j.val) = w) ∧
            (∀ r < fresh, mem' r = mem r)) ∧
        ((∃ (j : Fin n), j.val < k ∧ ¬ (g j args).Dom) → RMDiverges prog mem) := by
  intro k
  induction k with
  | zero =>
    intro hk
    refine ⟨[], fresh + n, (fun _ hi => by cases hi), le_refl _, fun mem args _ => ⟨?_, ?_⟩⟩
    · intro _; exact ⟨mem, ⟨0, rfl⟩, (fun _ hj => by omega), (fun _ _ => rfl)⟩
    · rintro ⟨_, hj, _⟩; omega
  | succ k ih =>
    intro hk
    obtain ⟨prog₁, R₁, hwf₁, hR₁, hspec₁⟩ := ih (Nat.le_of_succ_le hk)
    let jk : Fin n := ⟨k, hk⟩
    obtain ⟨prog₂, R₂, hwf₂, hR₂, hspec₂⟩ := hcomp jk
    let R := max R₁ R₂
    refine ⟨RMProg.seq prog₁ prog₂, R,
      RMProg.wf_seq (RMProg.wf_mono (le_max_left _ _) hwf₁)
        (RMProg.wf_mono (le_max_right _ _) hwf₂),
      le_trans hR₁ (le_max_left _ _), fun mem args hargs => ⟨?_, ?_⟩⟩
    · intro hall
      have hall₁ : ∀ j : Fin n, j.val < k → (g j args).Dom := fun j hj =>
        hall j (Nat.lt_succ_of_lt hj)
      obtain ⟨mem₁, hex₁, hvals₁, hpres₁⟩ := (hspec₁ mem args hargs).1 hall₁
      have hargs₁ : ∀ i : Fin m, mem₁ (ins.get i) = args.get i := fun i => by
        rw [hpres₁ (ins.get i) (hins_lt i), hargs i]
      have hdomk : (g jk args).Dom := hall jk (Nat.lt_succ_self k)
      obtain ⟨wk, hwk⟩ := Part.dom_iff_mem.1 hdomk
      obtain ⟨mem₂, hex₂, hout₂, hpres₂⟩ := (hspec₂ mem₁ args hargs₁).1 wk hwk
      refine ⟨mem₂, rmExits_seq hex₁ hex₂, ?_, ?_⟩
      · intro j hj w hw
        by_cases hjk : j.val = k
        · have hjEq : j = jk := Fin.ext hjk
          subst hjEq
          have : w = wk := Part.mem_unique hw hwk
          subst this
          exact hout₂
        · have hlt : j.val < k := by omega
          have hne : fresh + j.val ≠ fresh + jk.val := by simp [jk]; omega
          rw [hpres₂ (fresh + j.val) (by omega) hne]
          exact hvals₁ j hlt w hw
      · intro r hr
        rw [hpres₂ r (by omega) (by simp [jk]; omega), hpres₁ r hr]
    · rintro ⟨j, hj, hnd⟩
      by_cases hex : ∃ j' : Fin n, j'.val < k ∧ ¬ (g j' args).Dom
      · exact rmDiverges_seq_left ((hspec₁ mem args hargs).2 hex)
      · have hall₁ : ∀ j' : Fin n, j'.val < k → (g j' args).Dom := fun j' hj' => by
          by_contra h'
          exact hex ⟨j', hj', h'⟩
        have hjk : j = jk := by
          apply Fin.ext
          change j.val = k
          by_contra hne
          exact hex ⟨j, by omega, hnd⟩
        subst hjk
        obtain ⟨mem₁, hex₁, _, hpres₁⟩ := (hspec₁ mem args hargs).1 hall₁
        have hargs₁ : ∀ i : Fin m, mem₁ (ins.get i) = args.get i := fun i => by
          rw [hpres₁ (ins.get i) (hins_lt i), hargs i]
        exact rmDiverges_seq_right hex₁ ((hspec₂ mem₁ args hargs₁).2 hnd)

private theorem rm_compile_comp {m n : ℕ} {f : List.Vector ℕ n →. ℕ}
    (g : Fin n → List.Vector ℕ m →. ℕ)
    {ins : List.Vector ℕ m} {out fresh : ℕ} (hio : ValidIO ins out fresh)
    (hf : ∀ (ins' : List.Vector ℕ n) (out' fresh' : ℕ), ValidIO ins' out' fresh' →
      ∃ prog R, RMComputes prog R f ins' out' fresh')
    (hg : ∀ (i : Fin n) (ins' : List.Vector ℕ m) (out' fresh' : ℕ), ValidIO ins' out' fresh' →
      ∃ prog R, RMComputes prog R (g i) ins' out' fresh') :
    ∃ prog R, RMComputes prog R
      (fun v => (List.Vector.mOfFn fun i => g i v) >>= f) ins out fresh := by
  let tmp : List.Vector ℕ n := List.Vector.ofFn (fun i : Fin n => fresh + i.val)
  have hcomp_g : ∀ i : Fin n, ∃ prog R, RMComputes prog R (g i) ins (fresh + i.val) (fresh + n) :=
    fun i => hg i ins (fresh + i.val) (fresh + n)
      ⟨hio.1, fun j => lt_of_lt_of_le (hio.2.1 j) (Nat.le_add_right _ _),
        fun j => by have := hio.2.1 j; omega, Nat.add_lt_add_left i.isLt fresh⟩
  obtain ⟨progG, RG, hwfG, hRG, hspecG⟩ :=
    rm_compile_vec_prefix g ins fresh hio.2.1 hcomp_g n (le_refl n)
  have hioF : ValidIO tmp out (fresh + n) := by
    refine ⟨fun i j hij => ?_, fun i => ?_, fun i => ?_,
      lt_of_lt_of_le hio.2.2.2 (Nat.le_add_right _ _)⟩
    · simp only [tmp, List.Vector.get_ofFn]; intro h; exact hij (Fin.ext (by omega))
    · simp only [tmp, List.Vector.get_ofFn]; exact Nat.add_lt_add_left i.isLt fresh
    · simp only [tmp, List.Vector.get_ofFn]; have := hio.2.2.2; omega
  obtain ⟨progF, RF, hwfF, hRF, hspecF⟩ := hf tmp out (fresh + n) hioF
  let R := max RG RF
  refine ⟨RMProg.seq progG progF, R,
    RMProg.wf_seq (RMProg.wf_mono (le_max_left _ _) hwfG)
      (RMProg.wf_mono (le_max_right _ _) hwfF),
    le_trans (Nat.le_add_right fresh n) (le_trans hRG (le_max_left _ _)),
    fun mem args hargs => ⟨?_, ?_⟩⟩
  · intro w hw
    have hw' : w ∈ Part.bind (List.Vector.mOfFn fun i => g i args) f := hw
    obtain ⟨vec, hvec, hfw⟩ := Part.mem_bind_iff.1 hw'
    have hall : ∀ j : Fin n, j.val < n → (g j args).Dom := fun j _ =>
      Part.dom_iff_mem.2 ⟨vec.get j, mem_mOfFn_part.1 hvec j⟩
    obtain ⟨mem₁, hex₁, hvals₁, hpres₁⟩ := (hspecG mem args hargs).1 hall
    have htmp : ∀ j : Fin n, mem₁ (tmp.get j) = vec.get j := fun j => by
      simp only [tmp, List.Vector.get_ofFn]
      exact hvals₁ j j.isLt (vec.get j) (mem_mOfFn_part.1 hvec j)
    obtain ⟨mem₂, hex₂, hout₂, hpres₂⟩ := (hspecF mem₁ vec htmp).1 w hfw
    refine ⟨mem₂, rmExits_seq hex₁ hex₂, hout₂, fun r hr hne => ?_⟩
    rw [hpres₂ r (lt_of_lt_of_le hr (Nat.le_add_right _ _)) hne, hpres₁ r hr]
  · intro hnd
    by_cases hdomG : ∀ j : Fin n, (g j args).Dom
    · have hvecDom : (List.Vector.mOfFn fun i => g i args).Dom := dom_mOfFn_part.2 hdomG
      obtain ⟨vec, hvec⟩ := Part.dom_iff_mem.1 hvecDom
      have hndF : ¬ (f vec).Dom := fun hdomF => by
        obtain ⟨w, hw⟩ := Part.dom_iff_mem.1 hdomF
        have hmem : w ∈ Part.bind (List.Vector.mOfFn fun i => g i args) f :=
          Part.mem_bind_iff.2 ⟨vec, hvec, hw⟩
        exact hnd (Part.dom_iff_mem.2 ⟨w, hmem⟩)
      obtain ⟨mem₁, hex₁, hvals₁, _⟩ := (hspecG mem args hargs).1 (fun j _ => hdomG j)
      have htmp : ∀ j : Fin n, mem₁ (tmp.get j) = vec.get j := fun j => by
        simp only [tmp, List.Vector.get_ofFn]
        exact hvals₁ j j.isLt (vec.get j) (mem_mOfFn_part.1 hvec j)
      exact rmDiverges_seq_right hex₁ ((hspecF mem₁ vec htmp).2 hndF)
    · push Not at hdomG
      obtain ⟨j, hnj⟩ := hdomG
      exact rmDiverges_seq_left ((hspecG mem args hargs).2 ⟨j, j.isLt, hnj⟩)

private theorem rm_compile_prec {n : ℕ} {f : List.Vector ℕ n → ℕ}
    {g : List.Vector ℕ (n + 2) → ℕ}
    {ins : List.Vector ℕ (n + 1)} {out fresh : ℕ} (hio : ValidIO ins out fresh)
    (hf : ∀ (ins' : List.Vector ℕ n) (out' fresh' : ℕ), ValidIO ins' out' fresh' →
      ∃ prog R, RMComputes prog R (fun v => Part.some (f v)) ins' out' fresh')
    (hg : ∀ (ins' : List.Vector ℕ (n + 2)) (out' fresh' : ℕ), ValidIO ins' out' fresh' →
      ∃ prog R, RMComputes prog R (fun v => Part.some (g v)) ins' out' fresh') :
    ∃ prog R, RMComputes prog R
      (fun v => Part.some (v.head.rec (f v.tail) fun y IH => g (y ::ᵥ IH ::ᵥ v.tail)))
      ins out fresh := by
  let ctr := fresh
  let acc := fresh + 1
  let acc' := fresh + 2
  let fresh' := fresh + 3
  let ins₀ := ins.head
  let insTail := ins.tail
  have hins₀_eq : ins₀ = ins.get 0 := (List.Vector.get_zero ins).symm
  have hinsTail_eq : ∀ i : Fin n, insTail.get i = ins.get i.succ := fun i =>
    List.Vector.get_tail_succ ins i
  have hioF : ValidIO insTail acc fresh' := by
    refine ⟨fun i j hij => ?_, fun i => ?_, fun i => ?_, by omega⟩
    · rw [hinsTail_eq, hinsTail_eq]
      exact hio.1 i.succ j.succ (fun h => hij (Fin.succ_injective _ h))
    · rw [hinsTail_eq]; have := hio.2.1 i.succ; omega
    · rw [hinsTail_eq]; have := hio.2.1 i.succ; omega
  obtain ⟨progF, RF, hwfF, hRF, hspecF⟩ := hf insTail acc fresh' hioF
  let insG : List.Vector ℕ (n + 2) := ctr ::ᵥ acc ::ᵥ insTail
  have hioG : ValidIO insG acc' fresh' := by
    refine ⟨?_, ?_, ?_, by omega⟩
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> intro hij
      · exact False.elim (hij rfl)
      · revert hij
        refine Fin.cases ?_ (fun j'' => ?_) j' <;> intro hij
        · dsimp only [insG]
          rw [List.Vector.get_cons_zero, List.Vector.get_cons_succ, List.Vector.get_cons_zero]
          omega
        · dsimp only [insG]
          rw [List.Vector.get_cons_zero, List.Vector.get_cons_succ, List.Vector.get_cons_succ,
            hinsTail_eq]
          have := hio.2.1 j''.succ; omega
      · revert hij
        refine Fin.cases ?_ (fun i'' => ?_) i' <;> intro hij
        · dsimp only [insG]
          rw [List.Vector.get_cons_succ, List.Vector.get_cons_zero, List.Vector.get_cons_zero]
          omega
        · dsimp only [insG]
          rw [List.Vector.get_cons_succ, List.Vector.get_cons_succ, List.Vector.get_cons_zero,
            hinsTail_eq]
          have := hio.2.1 i''.succ; omega
      · revert hij
        refine Fin.cases ?_ (fun i'' => ?_) i' <;> refine Fin.cases ?_ (fun j'' => ?_) j' <;>
          intro hij
        · exact False.elim (hij rfl)
        · dsimp only [insG]
          rw [List.Vector.get_cons_succ, List.Vector.get_cons_zero, List.Vector.get_cons_succ,
            List.Vector.get_cons_succ, hinsTail_eq]
          have := hio.2.1 j''.succ; omega
        · dsimp only [insG]
          rw [List.Vector.get_cons_succ, List.Vector.get_cons_succ, List.Vector.get_cons_succ,
            List.Vector.get_cons_zero, hinsTail_eq]
          have := hio.2.1 i''.succ; omega
        · dsimp only [insG]
          rw [List.Vector.get_cons_succ, List.Vector.get_cons_succ, List.Vector.get_cons_succ,
            List.Vector.get_cons_succ, hinsTail_eq, hinsTail_eq]
          exact hio.1 i''.succ j''.succ
            (fun h => hij (congrArg Fin.succ (congrArg Fin.succ (Fin.succ_injective _ h))))
    · intro i
      refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun i'' => ?_) i') i
      · dsimp only [insG]; rw [List.Vector.get_cons_zero]; omega
      · dsimp only [insG]; rw [List.Vector.get_cons_succ, List.Vector.get_cons_zero]; omega
      · dsimp only [insG]
        rw [List.Vector.get_cons_succ, List.Vector.get_cons_succ, hinsTail_eq]
        have := hio.2.1 i''.succ; omega
    · intro i
      refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun i'' => ?_) i') i
      · dsimp only [insG]; rw [List.Vector.get_cons_zero]; omega
      · dsimp only [insG]; rw [List.Vector.get_cons_succ, List.Vector.get_cons_zero]; omega
      · dsimp only [insG]
        rw [List.Vector.get_cons_succ, List.Vector.get_cons_succ, hinsTail_eq]
        have := hio.2.1 i''.succ; omega
  obtain ⟨progG, RG, hwfG, hRG, hspecG⟩ := hg insG acc' fresh' hioG
  let stepBody : RMProg := RMProg.seq progG [.copy acc' acc 1, .inc ctr 2]
  let L := stepBody.length
  let loopProg : RMProg :=
    [RMInstr.jeq ctr ins₀ (L + 2) 1] ++ RMProg.shift 1 stepBody ++ [RMInstr.jeq ctr acc 0 0]
  let initProg : RMProg := RMProg.seq [RMInstr.zero ctr 1] progF
  let fullProg : RMProg := RMProg.seq (RMProg.seq initProg loopProg) [RMInstr.copy acc out 1]
  let R := max RF RG
  have hctr_ne_ins₀ : ctr ≠ ins₀ := by rw [hins₀_eq]; have := hio.2.1 0; omega
  have hwfStep : RMProg.WF R stepBody := by
    refine RMProg.wf_seq (RMProg.wf_mono (le_max_right _ _) hwfG) ?_
    intro instr hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact ⟨by dsimp only [acc', fresh', R] at *; omega,
        by dsimp only [acc, fresh', R] at *; omega,
        by dsimp only [acc', acc]; omega, by simp⟩
    · exact ⟨by dsimp only [ctr, fresh', R] at *; omega, le_refl _⟩
  have hwfLoop : RMProg.WF R loopProg := by
    have hlenLoop : loopProg.length = L + 2 := by
      simp [loopProg, RMProg.shift, L]
    intro instr hi
    rw [hlenLoop]
    simp only [loopProg, RMProg.shift, List.mem_append, List.mem_singleton, List.mem_map] at hi
    rcases hi with (rfl | ⟨i', hi', rfl⟩) | rfl
    · exact ⟨by dsimp only [ctr, fresh', R] at *; omega,
        by rw [hins₀_eq]; have := hio.2.1 0; dsimp only [fresh', R] at *; omega,
        hctr_ne_ins₀, le_refl _, by omega⟩
    · exact RMInstr.wf_mono (le_refl _) (by omega) (RMInstr.wf_shift (hwfStep i' hi'))
    · exact ⟨by dsimp only [ctr, fresh', R] at *; omega,
        by dsimp only [acc, fresh', R] at *; omega,
        by dsimp only [ctr, acc]; omega, Nat.zero_le _, Nat.zero_le _⟩
  have hwfInit : RMProg.WF R initProg := by
    refine RMProg.wf_seq ?_ (RMProg.wf_mono (le_max_left _ _) hwfF)
    intro instr hi; simp only [List.mem_singleton] at hi; subst hi
    exact ⟨by dsimp only [ctr, fresh', R] at *; omega, le_refl _⟩
  have hwfOut : RMProg.WF R [RMInstr.copy acc out 1] := by
    intro instr hi; simp only [List.mem_singleton] at hi; subst hi
    exact ⟨by dsimp only [acc, fresh', R] at *; omega,
      by have := hio.2.2.2; dsimp only [fresh', R] at *; omega,
      by have := hio.2.2.2; dsimp only [acc]; omega, le_refl _⟩
  refine ⟨fullProg, R, RMProg.wf_seq (RMProg.wf_seq hwfInit hwfLoop) hwfOut,
    by dsimp only [fresh', R] at *; omega,
    fun mem args hargs => ⟨?_, fun hnd => False.elim (hnd trivial)⟩⟩
  intro w hw
  rw [Part.mem_some_iff] at hw; subst hw
  -- Run initProg: sets ctr := 0, acc := f args.tail, preserves < fresh
  have hexZero : RMExits [RMInstr.zero ctr 1] mem (Function.update mem ctr 0) :=
    ⟨1, by simp [rmRun, rmStep]⟩
  have hmem0_tail : ∀ i : Fin n, Function.update mem ctr 0 (insTail.get i) = args.tail.get i := by
    intro i
    rw [hinsTail_eq, Function.update_of_ne (by have := hio.2.1 i.succ; omega),
      hargs i.succ, List.Vector.get_tail_succ]
  obtain ⟨mem₁, hexF, hacc₁, hpres₁⟩ := (hspecF (Function.update mem ctr 0) args.tail hmem0_tail).1
    (f args.tail) (Part.mem_some _)
  have hexInit : RMExits initProg mem mem₁ := rmExits_seq hexZero hexF
  have hctr₁ : mem₁ ctr = 0 := by
    rw [hpres₁ ctr (by omega) (by omega)]; simp
  have hpres_lt₁ : ∀ r < fresh, mem₁ r = mem r := fun r hr => by
    rw [hpres₁ r (by omega) (by omega), Function.update_of_ne (by omega)]
  -- Embed stepBody at offset 1 inside loopProg
  have hembBody : ∀ j < stepBody.length,
      loopProg[1 + j]? = (stepBody[j]?).map (RMInstr.shift 1) := by
    intro j hj
    have hlt : 1 + j < ([RMInstr.jeq ctr ins₀ (L + 2) 1] ++ RMProg.shift 1 stepBody).length := by
      simp [RMProg.shift]; omega
    simp only [loopProg]
    rw [List.getElem?_append_left hlt, List.getElem?_append_right (by simp)]
    simp [RMProg.shift]
  -- Induction on remaining iterations d = args.head - y
  have hloop_inv : ∀ (d y : ℕ) (mcur : ℕ → ℕ),
      y + d = args.head →
      mcur ctr = y →
      mcur acc = y.rec (f args.tail) (fun y' IH => g (y' ::ᵥ IH ::ᵥ args.tail)) →
      (∀ r < fresh, mcur r = mem r) →
      ∃ mfin, RMExits loopProg mcur mfin ∧
        mfin acc = args.head.rec (f args.tail) (fun y' IH => g (y' ::ᵥ IH ::ᵥ args.tail)) ∧
        ∀ r < fresh, mfin r = mem r := by
    intro d
    induction d with
    | zero =>
      intro y mcur hy hctr_eq hacc_eq hpres_cur
      have hy_eq : y = args.head := by omega
      subst hy_eq
      have hins₀_val : mcur ins₀ = args.head := by
        rw [hpres_cur ins₀ (by rw [hins₀_eq]; exact hio.2.1 0), hins₀_eq, hargs 0,
          List.Vector.get_zero]
      refine ⟨mcur, ⟨1, ?_⟩, hacc_eq, hpres_cur⟩
      simp [rmRun, rmStep, loopProg, RMProg.shift, L, hctr_eq, hins₀_val]
    | succ d ih =>
      intro y mcur hy hctr_eq hacc_eq hpres_cur
      have hins₀_val : mcur ins₀ = args.head := by
        rw [hpres_cur ins₀ (by rw [hins₀_eq]; exact hio.2.1 0), hins₀_eq, hargs 0,
          List.Vector.get_zero]
      have hne_guard : mcur ctr ≠ mcur ins₀ := by omega
      have hstep0 : rmStep loopProg 0 mcur = some (1, mcur) := by
        simp [rmStep, loopProg, hne_guard]
      let gArgs : List.Vector ℕ (n + 2) :=
        y ::ᵥ (y.rec (f args.tail) fun y' IH => g (y' ::ᵥ IH ::ᵥ args.tail)) ::ᵥ args.tail
      have hg_in : ∀ i : Fin (n + 2), mcur (insG.get i) = gArgs.get i := by
        intro i
        refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun i'' => ?_) i') i
        · dsimp only [insG, gArgs]; rw [List.Vector.get_cons_zero, List.Vector.get_cons_zero]
          exact hctr_eq
        · dsimp only [insG, gArgs]
          rw [List.Vector.get_cons_succ, List.Vector.get_cons_zero,
            List.Vector.get_cons_succ, List.Vector.get_cons_zero]
          exact hacc_eq
        · dsimp only [insG, gArgs]
          rw [List.Vector.get_cons_succ, List.Vector.get_cons_succ,
            List.Vector.get_cons_succ, List.Vector.get_cons_succ,
            hinsTail_eq, List.Vector.get_tail_succ]
          rw [hpres_cur (ins.get i''.succ) (hio.2.1 i''.succ), hargs i''.succ]
      obtain ⟨mG, hexG, hacc'G, hpresG⟩ := (hspecG mcur gArgs hg_in).1 (g gArgs) (Part.mem_some _)
      let mNext := Function.update (Function.update mG acc (mG acc')) ctr (mG ctr + 1)
      have hexUpd : RMExits [RMInstr.copy acc' acc 1, RMInstr.inc ctr 2] mG mNext :=
        ⟨2, by simp [rmRun, rmStep, mNext, Function.update_of_ne (by omega : ctr ≠ acc)]⟩
      obtain ⟨kStep, hkStep⟩ := rmExits_seq hexG hexUpd
      have hStepEmb := rmRun_embed hembBody hkStep
      simp only [Nat.add_zero] at hStepEmb
      have hback : rmStep loopProg (1 + L) mNext = some (0, mNext) := by
        have hidx : loopProg[1 + L]? = some (RMInstr.jeq ctr acc 0 0) := by
          have hlen1 :
              ([RMInstr.jeq ctr ins₀ (L + 2) 1] ++ RMProg.shift 1 stepBody).length = 1 + L := by
            simp [RMProg.shift, L]; omega
          simp only [loopProg]
          rw [List.getElem?_append_right (by omega), hlen1, Nat.sub_self]
          rfl
        simp [rmStep, hidx]
      have hctrNext : mNext ctr = y + 1 := by
        have hmGctr : mG ctr = y := by rw [hpresG ctr (by omega) (by omega), hctr_eq]
        simp [mNext, hmGctr]
      have haccNext : mNext acc =
          (y + 1).rec (f args.tail) (fun y' IH => g (y' ::ᵥ IH ::ᵥ args.tail)) := by
        simp [mNext, Function.update_of_ne (by omega : acc ≠ ctr), hacc'G, gArgs]
      have hpresNext : ∀ r < fresh, mNext r = mem r := fun r hr => by
        simp only [mNext, Function.update_of_ne (by omega : r ≠ ctr),
          Function.update_of_ne (by omega : r ≠ acc)]
        rw [hpresG r (by omega) (by omega), hpres_cur r hr]
      obtain ⟨mfin, ⟨kRest, hkRest⟩, haccFin, hpresFin⟩ :=
        ih (y + 1) mNext (by omega) hctrNext haccNext hpresNext
      refine ⟨mfin, ⟨1 + kStep + 1 + kRest, ?_⟩, haccFin, hpresFin⟩
      have h1 : rmRun loopProg (1 + kStep) 0 mcur = some (1 + L, mNext) := by
        rw [rmRun_add]; simp only [rmRun, hstep0, Option.bind_some]; exact hStepEmb
      have h2 : rmRun loopProg (1 + kStep + 1) 0 mcur = some (0, mNext) := by
        rw [rmRun_add, h1]; simp [rmRun, hback]
      rw [rmRun_add, h2]; exact hkRest
  obtain ⟨mfin, hexLoop, haccFin, hpresFin⟩ :=
    hloop_inv args.head 0 mem₁ (Nat.zero_add _) hctr₁ hacc₁ hpres_lt₁
  let mOut := Function.update mfin out (mfin acc)
  have hexOut : RMExits [RMInstr.copy acc out 1] mfin mOut := ⟨1, by simp [rmRun, rmStep, mOut]⟩
  refine ⟨mOut, rmExits_seq (rmExits_seq hexInit hexLoop) hexOut, by simp [mOut, haccFin],
    fun r hr hne => by dsimp only [mOut]; rw [Function.update_of_ne hne, hpresFin r hr]⟩

/-- Every `Nat.Primrec'` function compiles to a well-formed register program. -/
theorem rm_compile_primrec' {m : ℕ} {f : List.Vector ℕ m → ℕ} (hf : Nat.Primrec' f) :
    ∀ (ins : List.Vector ℕ m) (out fresh : ℕ), ValidIO ins out fresh →
      ∃ prog R, RMComputes prog R (fun v => Part.some (f v)) ins out fresh := by
  induction hf with
  | zero => intro ins out fresh hio; exact rm_compile_zero hio
  | succ => intro ins out fresh hio; exact rm_compile_succ hio
  | get i => intro ins out fresh hio; exact rm_compile_get i hio
  | @comp _ _ f₀ g _ _ ihf ihg =>
    intro ins out fresh hio
    obtain ⟨prog, R, hcomp⟩ := rm_compile_comp (fun i v => Part.some (g i v)) hio ihf ihg
    refine ⟨prog, R, hcomp.1, hcomp.2.1, fun mem args hargs => ?_⟩
    have hsp := hcomp.2.2 mem args hargs
    have heq : (List.Vector.mOfFn fun i => Part.some (g i args)) >>= (fun v => Part.some (f₀ v)) =
        Part.some (f₀ (List.Vector.ofFn fun i => g i args)) := by
      rw [Vector.mOfFn_part_some]
      simp
    simpa [heq] using hsp
  | prec _ _ ihf ihg =>
    intro ins out fresh hio
    exact rm_compile_prec hio ihf ihg

private theorem rm_compile_rfind {n : ℕ} {f : List.Vector ℕ (n + 1) → ℕ}
    {ins : List.Vector ℕ n} {out fresh : ℕ} (hio : ValidIO ins out fresh)
    (hf : ∀ (ins' : List.Vector ℕ (n + 1)) (out' fresh' : ℕ), ValidIO ins' out' fresh' →
      ∃ prog R, RMComputes prog R (fun v => Part.some (f v)) ins' out' fresh') :
    ∃ prog R, RMComputes prog R
      (fun v => Nat.rfind fun k => Part.some (decide (f (k ::ᵥ v) = 0))) ins out fresh := by
  let kReg := fresh
  let res := fresh + 1
  let zeroReg := fresh + 2
  let fresh' := fresh + 3
  let insF : List.Vector ℕ (n + 1) := kReg ::ᵥ ins
  have hioF : ValidIO insF res fresh' := by
    refine ⟨?_, ?_, ?_, by omega⟩
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> intro hij
      · exact False.elim (hij rfl)
      · dsimp only [insF]; rw [List.Vector.get_cons_zero, List.Vector.get_cons_succ]
        have := hio.2.1 j'; omega
      · dsimp only [insF]; rw [List.Vector.get_cons_succ, List.Vector.get_cons_zero]
        have := hio.2.1 i'; omega
      · dsimp only [insF]; rw [List.Vector.get_cons_succ, List.Vector.get_cons_succ]
        exact hio.1 i' j' (fun h => hij (congrArg Fin.succ h))
    · intro i
      refine Fin.cases ?_ (fun i' => ?_) i
      · dsimp only [insF]; rw [List.Vector.get_cons_zero]; omega
      · dsimp only [insF]; rw [List.Vector.get_cons_succ]; have := hio.2.1 i'; omega
    · intro i
      refine Fin.cases ?_ (fun i' => ?_) i
      · dsimp only [insF]; rw [List.Vector.get_cons_zero]; omega
      · dsimp only [insF]; rw [List.Vector.get_cons_succ]; have := hio.2.1 i'; omega
  obtain ⟨progF, RF, hwfF, hRF, hspecF⟩ := hf insF res fresh' hioF
  let L := progF.length
  let loopProg : RMProg :=
    progF ++ [RMInstr.jeq res zeroReg (L + 2) (L + 1), RMInstr.inc kReg 0]
  let initProg : RMProg := [RMInstr.zero kReg 1, RMInstr.zero zeroReg 2]
  let fullProg : RMProg := RMProg.seq (RMProg.seq initProg loopProg) [RMInstr.copy kReg out 1]
  have hlenLoop : loopProg.length = L + 2 := by simp [loopProg, L]
  have hwfLoop : RMProg.WF RF loopProg := by
    intro instr hi
    rw [hlenLoop]
    simp only [loopProg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with h | rfl | rfl
    · exact RMInstr.wf_mono (le_refl _) (by omega) (hwfF instr h)
    · exact ⟨by dsimp only [res, fresh'] at *; omega,
        by dsimp only [zeroReg, fresh'] at *; omega,
        by dsimp only [res, zeroReg]; omega, le_refl _, by omega⟩
    · exact ⟨by dsimp only [kReg, fresh'] at *; omega, Nat.zero_le _⟩
  have hwfInit : RMProg.WF RF initProg := by
    intro instr hi
    simp only [initProg, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact ⟨by dsimp only [kReg, fresh'] at *; omega, by simp [initProg]⟩
    · exact ⟨by dsimp only [zeroReg, fresh'] at *; omega, by simp [initProg]⟩
  have hwfOut : RMProg.WF RF [RMInstr.copy kReg out 1] := by
    intro instr hi; simp only [List.mem_singleton] at hi; subst hi
    exact ⟨by dsimp only [kReg, fresh'] at *; omega,
      by have := hio.2.2.2; dsimp only [fresh'] at *; omega,
      by have := hio.2.2.2; dsimp only [kReg]; omega, le_refl _⟩
  have hembF : ∀ j < progF.length,
      loopProg[0 + j]? = (progF[j]?).map (RMInstr.shift 0) := by
    intro j hj
    simp only [Nat.zero_add, loopProg, List.getElem?_append_left hj]
    cases hg : progF[j]? with
    | none => rfl
    | some instr => cases instr <;> simp [RMInstr.shift]
  refine ⟨fullProg, RF, RMProg.wf_seq (RMProg.wf_seq hwfInit hwfLoop) hwfOut,
    by dsimp only [fresh'] at *; omega, fun mem args hargs => ?_⟩
  let m0 := Function.update (Function.update mem kReg 0) zeroReg 0
  have hexInit : RMExits initProg mem m0 := ⟨2, by simp [rmRun, rmStep, initProg, m0]⟩
  have hm0_k : m0 kReg = 0 := by simp [m0, Function.update_of_ne (by omega : kReg ≠ zeroReg)]
  have hm0_z : m0 zeroReg = 0 := by simp [m0]
  have hm0_pres : ∀ r < fresh, m0 r = mem r := fun r hr => by
    simp [m0, Function.update_of_ne (by omega : r ≠ zeroReg),
      Function.update_of_ne (by omega : r ≠ kReg)]
  -- One iteration of loopProg when f(y :: args) ≠ 0 advances kReg from y to y + 1 in ≥ 1 step
  have hiter_ne : ∀ (y : ℕ) (mcur : ℕ → ℕ),
      mcur kReg = y → mcur zeroReg = 0 → (∀ r < fresh, mcur r = mem r) →
      f (y ::ᵥ args) ≠ 0 →
      ∃ kStep mNext, 0 < kStep ∧
        rmRun loopProg kStep 0 mcur = some (0, mNext) ∧
        mNext kReg = y + 1 ∧ mNext zeroReg = 0 ∧ (∀ r < fresh, mNext r = mem r) := by
    intro y mcur hk hz hpres hne
    have hin : ∀ i : Fin (n + 1), mcur (insF.get i) = (y ::ᵥ args).get i := by
      intro i
      refine Fin.cases ?_ (fun i' => ?_) i
      · dsimp only [insF]; rw [List.Vector.get_cons_zero, List.Vector.get_cons_zero]; exact hk
      · dsimp only [insF]; rw [List.Vector.get_cons_succ, List.Vector.get_cons_succ]
        rw [hpres _ (hio.2.1 i'), hargs i']
    obtain ⟨mF, ⟨kF, hkF⟩, hresF, hpresF⟩ :=
      (hspecF mcur (y ::ᵥ args) hin).1 (f (y ::ᵥ args)) (Part.mem_some _)
    have hFemb := rmRun_embed hembF hkF
    simp only [Nat.zero_add] at hFemb
    have hmF_z : mF zeroReg = 0 := by rw [hpresF zeroReg (by omega) (by omega), hz]
    have hmF_k : mF kReg = y := by rw [hpresF kReg (by omega) (by omega), hk]
    have hjeq : rmStep loopProg L mF = some (L + 1, mF) := by
      have hidx : loopProg[L]? = some (RMInstr.jeq res zeroReg (L + 2) (L + 1)) := by
        simp [loopProg, L]
      simp [rmStep, hidx, hresF, hmF_z, hne]
    let mNext := Function.update mF kReg (mF kReg + 1)
    have hinc : rmStep loopProg (L + 1) mF = some (0, mNext) := by
      have hidx : loopProg[L + 1]? = some (RMInstr.inc kReg 0) := by
        simp only [loopProg]
        rw [List.getElem?_append_right (by omega : progF.length ≤ L + 1)]
        have : L + 1 - progF.length = 1 := by omega
        simp [this]
      simp [rmStep, hidx, mNext]
    refine ⟨kF + 2, mNext, by omega, ?_, ?_, ?_, ?_⟩
    · rw [rmRun_add, hFemb]
      simp only [Option.bind_some, rmRun]
      change (rmStep loopProg L mF).bind (fun p => (rmStep loopProg p.1 p.2).bind _) = _
      rw [hjeq]
      simp only [Option.bind_some]
      rw [hinc]
      rfl
    · simp [mNext, hmF_k]
    · dsimp only [mNext]; rw [Function.update_of_ne (by omega : zeroReg ≠ kReg), hmF_z]
    · intro r hr
      dsimp only [mNext]
      rw [Function.update_of_ne (by omega : r ≠ kReg), hpresF r (by omega) (by omega), hpres r hr]
  constructor
  · intro n₀ hn₀
    let p : ℕ →. Bool := fun k => Part.some (decide (f (k ::ᵥ args) = 0))
    have hmem : n₀ ∈ Nat.rfind p := hn₀
    obtain ⟨hzero, hmin⟩ := (Nat.mem_rfind (p := p)).1 hmem
    simp only [p, Part.mem_some_iff] at hzero
    have hzero' : f (n₀ ::ᵥ args) = 0 := of_decide_eq_true hzero.symm
    -- Induction to reach kReg = n₀
    have hreach : ∀ y ≤ n₀, ∃ my,
        (∃ k, rmRun loopProg k 0 m0 = some (0, my)) ∧
        my kReg = y ∧ my zeroReg = 0 ∧ (∀ r < fresh, my r = mem r) := by
      intro y
      induction y with
      | zero => intro _; exact ⟨m0, ⟨0, rfl⟩, hm0_k, hm0_z, hm0_pres⟩
      | succ y ih =>
        intro hle
        obtain ⟨my, ⟨k₁, hk₁⟩, hyk, hyz, hypres⟩ := ih (Nat.le_of_succ_le hle)
        have hne : f (y ::ᵥ args) ≠ 0 := by
          have hfalse := hmin (Nat.lt_of_succ_le hle)
          simp only [p, Part.mem_some_iff] at hfalse
          exact decide_eq_false_iff_not.1 hfalse.symm
        obtain ⟨k₂, mNext, _, hk₂, hk', hz', hpres'⟩ := hiter_ne y my hyk hyz hypres hne
        refine ⟨mNext, ⟨k₁ + k₂, ?_⟩, hk', hz', hpres'⟩
        rw [rmRun_add, hk₁]; exact hk₂
    obtain ⟨mn, ⟨kPre, hkPre⟩, hnk, hnz, hnpres⟩ := hreach n₀ (le_refl _)
    have hin : ∀ i : Fin (n + 1), mn (insF.get i) = (n₀ ::ᵥ args).get i := by
      intro i
      refine Fin.cases ?_ (fun i' => ?_) i
      · dsimp only [insF]; rw [List.Vector.get_cons_zero, List.Vector.get_cons_zero]; exact hnk
      · dsimp only [insF]; rw [List.Vector.get_cons_succ, List.Vector.get_cons_succ]
        rw [hnpres _ (hio.2.1 i'), hargs i']
    obtain ⟨mF, ⟨kF, hkF⟩, hresF, hpresF⟩ :=
      (hspecF mn (n₀ ::ᵥ args) hin).1 (f (n₀ ::ᵥ args)) (Part.mem_some _)
    have hFemb := rmRun_embed hembF hkF
    simp only [Nat.zero_add] at hFemb
    have hmF_z : mF zeroReg = 0 := by rw [hpresF zeroReg (by omega) (by omega), hnz]
    have hmF_k : mF kReg = n₀ := by rw [hpresF kReg (by omega) (by omega), hnk]
    have hjeq : rmStep loopProg L mF = some (L + 2, mF) := by
      have hidx : loopProg[L]? = some (RMInstr.jeq res zeroReg (L + 2) (L + 1)) := by
        simp [loopProg, L]
      simp [rmStep, hidx, hresF, hmF_z, hzero']
    have hexLoop : RMExits loopProg m0 mF := by
      refine ⟨kPre + kF + 1, ?_⟩
      rw [rmRun_add, rmRun_add, hkPre]
      simp only [Option.bind_some]
      rw [hFemb]
      simp only [Option.bind_some, rmRun]
      change (rmStep loopProg L mF).bind _ = _
      rw [hjeq, hlenLoop]
      rfl
    let mOut := Function.update mF out (mF kReg)
    have hexOut : RMExits [RMInstr.copy kReg out 1] mF mOut := ⟨1, by simp [rmRun, rmStep, mOut]⟩
    refine ⟨mOut, rmExits_seq (rmExits_seq hexInit hexLoop) hexOut,
      by simp [mOut, hmF_k], fun r hr hne => ?_⟩
    dsimp only [mOut]
    rw [Function.update_of_ne hne, hpresF r (by omega) (by omega), hnpres r hr]
  · intro hnd
    have hall_ne : ∀ y : ℕ, f (y ::ᵥ args) ≠ 0 := by
      intro y hy
      apply hnd
      let p : ℕ →. Bool := fun k => Part.some (decide (f (k ::ᵥ args) = 0))
      exact (Nat.rfind_dom (p := p)).2 ⟨y, by simp [p, hy], fun _ => trivial⟩
    have hdivLoop : RMDiverges loopProg m0 := by
      -- For every y, there is a run of length ≥ y returning to pc = 0
      have hlong : ∀ y, ∃ k ≥ y, ∃ my,
          rmRun loopProg k 0 m0 = some (0, my) ∧
          my kReg = y ∧ my zeroReg = 0 ∧ (∀ r < fresh, my r = mem r) := by
        intro y
        induction y with
        | zero => exact ⟨0, le_refl _, m0, rfl, hm0_k, hm0_z, hm0_pres⟩
        | succ y ih =>
          obtain ⟨k₁, hge₁, my, hk₁, hyk, hyz, hypres⟩ := ih
          obtain ⟨k₂, mNext, hpos₂, hk₂, hk', hz', hpres'⟩ :=
            hiter_ne y my hyk hyz hypres (hall_ne y)
          refine ⟨k₁ + k₂, by omega, mNext, ?_, hk', hz', hpres'⟩
          rw [rmRun_add, hk₁]; exact hk₂
      intro k
      obtain ⟨K, hge, my, hrunK, _, _, _⟩ := hlong (k + 1)
      have hsum : k + (K - k) = K := by omega
      rw [← hsum] at hrunK
      obtain ⟨⟨pc, mem'⟩, hpre, hrem⟩ := rmRun_prefix_some hrunK
      have hpc : pc < loopProg.length := by
        cases hd : K - k with
        | zero => omega
        | succ d =>
          rw [hd] at hrem
          simp only [rmRun] at hrem
          cases hs : rmStep loopProg pc mem' with
          | none => rw [hs] at hrem; cases hrem
          | some _ => exact lt_length_of_rmStep_some hs
      exact ⟨pc, hpc, mem', hpre⟩
    exact rmDiverges_seq_left (rmDiverges_seq_right hexInit hdivLoop)

/-- Every `Nat.Partrec'` function compiles to a well-formed register program. -/
theorem rm_compile_partrec' {m : ℕ} {f : List.Vector ℕ m →. ℕ} (hf : Nat.Partrec' f) :
    ∀ (ins : List.Vector ℕ m) (out fresh : ℕ), ValidIO ins out fresh →
      ∃ prog R, RMComputes prog R f ins out fresh := by
  induction hf with
  | prim hprim => exact rm_compile_primrec' hprim
  | comp g _ _ ihf ihg =>
    intro ins out fresh hio
    exact rm_compile_comp g hio ihf ihg
  | rfind _ ih =>
    intro ins out fresh hio
    exact rm_compile_rfind hio ih

/-- Every Mathlib `Partrec` function `List.Vector ℕ m →. ℕ` compiles to a well-formed
register program. -/
theorem rm_compile_partrec {m : ℕ} {f : List.Vector ℕ m →. ℕ} (hf : Partrec f) :
    ∀ (ins : List.Vector ℕ m) (out fresh : ℕ), ValidIO ins out fresh →
      ∃ prog R, RMComputes prog R f ins out fresh :=
  rm_compile_partrec' (Nat.Partrec'.of_part hf)

end Papers.arxiv_2302_14622
