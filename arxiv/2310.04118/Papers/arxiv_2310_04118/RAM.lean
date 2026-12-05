module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Muñoz, Cristian Riveros, Stijn
   Vansummeren, "Enumeration and updates for conjunctive linear algebra queries through
   expressibility", arXiv:2310.04118, https://arxiv.org/abs/2310.04118, DOI:
   https://doi.org/10.46298/lmcs-22(1:1)2025. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Papers.arxiv_2310_04118.Encodings

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform-Cost Semiring RAM Model, Enumeration/Dynamic Complexity, and Conjectures

This module formalizes the uniform-cost Random Access Machine (RAM) computational model over a
commutative semiring `K` used in Section 6 and Appendices B–C of `arXiv:2310.04118`:

- **Machine model (`URAMOps`, `URAMState`, `URAMInstr`, `URAMStmt`, `URAMExec`)**:
  A structured first-order uniform-cost multi-bank RAM with natural-number registers/arrays and
  semiring-`K` registers/arrays, supporting unit-cost integer arithmetic, indirect array access,
  semiring `0, 1, +, *, == 0`, optional unit-cost `natCast` (`allowNatCast : Bool`), and optional
  semiring-specific binary operations (`extraBin`, e.g., subtraction for rings and `ℕ`).
- **Frame & composition lemmas**: determinism, bank/register shifting (`shiftBanks`, `shiftRegs`),
  and frame preservation on untouched banks/registers.
- **Collision-free tuple addressing (`cantorPair`, `encodeTuple`)**: `O(k)`-step injective encoding
  of `k`-tuples into `ℕ` addresses via Cantor pairing.
- **Growth bound without `natCast` (`uram_noNatCast_growth_bound`)**: over `ℕ` with
  `allowNatCast = false`, a `T`-step program starting from `K`-values `≤ M` (`M ≥ 2`) can produce
  `K`-values at most `M ^ (2 ^ T)` (used to witness the necessity of `allowNatCast = true` for
  `lem:ineq-part-in-cdolin` over `ℕ`).
- **Enumeration & dynamic complexity (`EnumClass`, `CDOLIN`, `DynClass`, `Maintainable`,
  `UniformBoundedMaintainable`)** and query answer sets `FOQuery.ansEnum`, `CQ.ansEnum`,
  `SumMatlangQuery.ansEnum`.
- **`SumMaintainable`**: `URAM`-implementable constant-time multiset-sum data structure, with
  verified concrete witnesses for `BoolSemiring`, every `CommRing` (including `ℤ` and `ℝ`), and `ℕ`.
- **Fine-grained complexity conjectures**: `SparseBMMConjecture`, `TriangleDetectionConjecture`,
  `HypercliqueConjecture`, and `OMvConjecture` formalized directly on `URAM`.
-/

namespace Papers.arxiv_2310_04118

public section

/-! ## 1. Uniform-Cost Semiring RAM (`URAM`) -/

/-- Semiring-specific primitive operations available at unit cost on a `URAM` over `K`.
Standard operations (`0`, `1`, `+`, `*`, zero-test) are always available; `allowNatCast` gates
unit-cost conversion `n ↦ (n : K)`, and `extraBin` provides optional extra binary operations
(such as subtraction in a ring or truncated subtraction in `ℕ`). -/
public structure URAMOps (K : Type*) [CommSemiring K] where
  /-- Whether unit-cost `n ↦ (n : K)` from a natural-number register is enabled. -/
  allowNatCast : Bool := true
  /-- Optional extra unit-cost binary operations on `K` (e.g., `Sub.sub` for rings or `ℕ`). -/
  extraBin : List (K → K → K) := []

namespace URAMOps

/-- Standard uniform-cost RAM operations over a commutative semiring `K` (with `natCast`). -/
@[expose] public def standard (K : Type*) [CommSemiring K] : URAMOps K :=
  { allowNatCast := true, extraBin := [] }

/-- Restricted RAM operations over `K` without unit-cost `natCast`. -/
@[expose] public def noNatCast (K : Type*) [CommSemiring K] : URAMOps K :=
  { allowNatCast := false, extraBin := [] }

/-- Uniform-cost RAM operations over `K` equipped with unit-cost subtraction `a - b`. -/
@[expose] public def withSub (K : Type*) [CommSemiring K] [Sub K] : URAMOps K :=
  { allowNatCast := true, extraBin := [(· - ·)] }

end URAMOps

/-- Machine state of a multi-bank uniform-cost RAM over `K`. -/
@[ext]
public structure URAMState (K : Type*) where
  /-- Natural-number registers. -/
  nReg : ℕ → ℕ
  /-- Semiring `K` registers. -/
  kReg : ℕ → K
  /-- Indexed natural-number memory banks (`bank → addr → ℕ`). -/
  nMem : ℕ → ℕ → ℕ
  /-- Indexed semiring memory banks (`bank → addr → K`). -/
  kMem : ℕ → ℕ → K

namespace URAMState

/-- All-zero initial `URAMState`. -/
@[expose] public def empty (K : Type*) [Zero K] : URAMState K where
  nReg := fun _ => 0
  kReg := fun _ => 0
  nMem := fun _ _ => 0
  kMem := fun _ _ => 0

/-- Update natural-number register `r` to `v`. -/
@[expose] public def setNReg {K : Type*} (σ : URAMState K) (r v : ℕ) : URAMState K :=
  { σ with nReg := Function.update σ.nReg r v }

/-- Update semiring register `r` to `v`. -/
@[expose] public def setKReg {K : Type*} (σ : URAMState K) (r : ℕ) (v : K) : URAMState K :=
  { σ with kReg := Function.update σ.kReg r v }

/-- Update natural-number memory cell `(b, a)` to `v`. -/
@[expose] public def setNMem {K : Type*} (σ : URAMState K) (b a v : ℕ) : URAMState K :=
  { σ with nMem := Function.update σ.nMem b (Function.update (σ.nMem b) a v) }

/-- Update semiring memory cell `(b, a)` to `v`. -/
@[expose] public def setKMem {K : Type*} (σ : URAMState K) (b a : ℕ) (v : K) : URAMState K :=
  { σ with kMem := Function.update σ.kMem b (Function.update (σ.kMem b) a v) }

end URAMState

/-- Unit-cost binary operations on natural-number registers. -/
public inductive NBinOp where
  | add | sub | mul | div | mod | eq | lt | le | min
  deriving DecidableEq, Repr

/-- Semantics of `NBinOp`. -/
@[expose] public def NBinOp.eval : NBinOp → ℕ → ℕ → ℕ
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a / b
  | .mod, a, b => a % b
  | .eq, a, b => if a = b then 1 else 0
  | .lt, a, b => if a < b then 1 else 0
  | .le, a, b => if a ≤ b then 1 else 0
  | .min, a, b => Nat.min a b

/-- Atomic unit-cost instructions of `URAM`. -/
public inductive URAMInstr where
  | nConst (dst val : ℕ)
  | nCopy (dst src : ℕ)
  | nBin (op : NBinOp) (dst r₁ r₂ : ℕ)
  | nLoad (dst bank idxReg : ℕ)
  | nStore (bank idxReg valReg : ℕ)
  | kZero (dst : ℕ)
  | kOne (dst : ℕ)
  | kCopy (dst src : ℕ)
  | kAdd (dst r₁ r₂ : ℕ)
  | kMul (dst r₁ r₂ : ℕ)
  | kIsZero (nDst kSrc : ℕ)
  | kLoad (dst bank idxReg : ℕ)
  | kStore (bank idxReg valReg : ℕ)
  | kNatCast (kDst nSrc : ℕ)
  | kExtra (idx dst r₁ r₂ : ℕ)
  deriving DecidableEq, Repr

/-- Structured imperative `URAM` programs. -/
public inductive URAMStmt where
  | skip
  | instr (i : URAMInstr)
  | seq (s₁ s₂ : URAMStmt)
  | ifnz (reg : ℕ) (sThen sElse : URAMStmt)
  | whileNz (reg : ℕ) (body : URAMStmt)
  deriving DecidableEq, Repr

/-- Sequential composition of a list of `URAMStmt`s. -/
@[expose] public def URAMStmt.seqList : List URAMStmt → URAMStmt
  | [] => .skip
  | [s] => s
  | s :: ss => .seq s (seqList ss)

/-- Validity of an instruction with respect to `ops : URAMOps K`. -/
@[expose] public def URAMInstr.Valid {K : Type*} [CommSemiring K] (ops : URAMOps K) :
    URAMInstr → Prop
  | .kNatCast _ _ => ops.allowNatCast = true
  | .kExtra idx _ _ _ => idx < ops.extraBin.length
  | _ => True

/-- Validity of a `URAMStmt` with respect to `ops : URAMOps K`. -/
@[expose] public def URAMStmt.Valid {K : Type*} [CommSemiring K] (ops : URAMOps K) :
    URAMStmt → Prop
  | .skip => True
  | .instr i => i.Valid ops
  | .seq s₁ s₂ => s₁.Valid ops ∧ s₂.Valid ops
  | .ifnz _ s₁ s₂ => s₁.Valid ops ∧ s₂.Valid ops
  | .whileNz _ b => b.Valid ops

public theorem URAMStmt.seqList_valid {K : Type*} [CommSemiring K] (ops : URAMOps K)
    {ss : List URAMStmt} (h : ∀ s ∈ ss, s.Valid ops) : (URAMStmt.seqList ss).Valid ops := by
  induction ss with
  | nil => trivial
  | cons s rest ih =>
    cases rest with
    | nil => exact h s List.mem_cons_self
    | cons s' rs =>
      exact ⟨h s List.mem_cons_self, ih fun t ht => h t (List.mem_cons_of_mem s ht)⟩

/-- Single-step execution of a `URAMInstr`. -/
@[expose] public noncomputable def URAMInstr.step {K : Type*} [CommSemiring K]
    (ops : URAMOps K) (i : URAMInstr) (σ : URAMState K) : URAMState K :=
  match i with
  | .nConst dst val => σ.setNReg dst val
  | .nCopy dst src => σ.setNReg dst (σ.nReg src)
  | .nBin op dst r₁ r₂ => σ.setNReg dst (op.eval (σ.nReg r₁) (σ.nReg r₂))
  | .nLoad dst b rIdx => σ.setNReg dst (σ.nMem b (σ.nReg rIdx))
  | .nStore b rIdx rVal => σ.setNMem b (σ.nReg rIdx) (σ.nReg rVal)
  | .kZero dst => σ.setKReg dst 0
  | .kOne dst => σ.setKReg dst 1
  | .kCopy dst src => σ.setKReg dst (σ.kReg src)
  | .kAdd dst r₁ r₂ => σ.setKReg dst (σ.kReg r₁ + σ.kReg r₂)
  | .kMul dst r₁ r₂ => σ.setKReg dst (σ.kReg r₁ * σ.kReg r₂)
  | .kIsZero nDst kSrc =>
    σ.setNReg nDst (@ite _ (σ.kReg kSrc = 0) (Classical.propDecidable _) 1 0)
  | .kLoad dst b rIdx => σ.setKReg dst (σ.kMem b (σ.nReg rIdx))
  | .kStore b rIdx rVal => σ.setKMem b (σ.nReg rIdx) (σ.kReg rVal)
  | .kNatCast kDst nSrc => σ.setKReg kDst (σ.nReg nSrc : K)
  | .kExtra idx dst r₁ r₂ =>
    if h : idx < ops.extraBin.length then
      σ.setKReg dst ((ops.extraBin[idx]'h) (σ.kReg r₁) (σ.kReg r₂))
    else σ

/-- Big-step operational semantics `URAMExec ops s σ σ' steps`: running `s` from `σ` terminates
in state `σ'` taking exactly `steps` unit-cost steps. -/
public inductive URAMExec {K : Type*} [CommSemiring K] (ops : URAMOps K) :
    URAMStmt → URAMState K → URAMState K → ℕ → Prop where
  | skip (σ : URAMState K) : URAMExec ops .skip σ σ 0
  | instr (i : URAMInstr) (σ : URAMState K) : URAMExec ops (.instr i) σ (i.step ops σ) 1
  | seq {s₁ s₂ σ₀ σ₁ σ₂ t₁ t₂}
      (h₁ : URAMExec ops s₁ σ₀ σ₁ t₁) (h₂ : URAMExec ops s₂ σ₁ σ₂ t₂) :
      URAMExec ops (.seq s₁ s₂) σ₀ σ₂ (t₁ + t₂)
  | ifnz_true {r s₁ s₂ σ σ' t} (hr : σ.nReg r ≠ 0) (h : URAMExec ops s₁ σ σ' t) :
      URAMExec ops (.ifnz r s₁ s₂) σ σ' (t + 1)
  | ifnz_false {r s₁ s₂ σ σ' t} (hr : σ.nReg r = 0) (h : URAMExec ops s₂ σ σ' t) :
      URAMExec ops (.ifnz r s₁ s₂) σ σ' (t + 1)
  | while_false {r b σ} (hr : σ.nReg r = 0) :
      URAMExec ops (.whileNz r b) σ σ 1
  | while_true {r b σ₀ σ₁ σ₂ t₁ t₂} (hr : σ₀.nReg r ≠ 0)
      (h₁ : URAMExec ops b σ₀ σ₁ t₁) (h₂ : URAMExec ops (.whileNz r b) σ₁ σ₂ t₂) :
      URAMExec ops (.whileNz r b) σ₀ σ₂ (t₁ + t₂ + 1)

/-- `URAMExec` is deterministic: both final state and step count are uniquely determined. -/
public theorem URAMExec.deterministic {K : Type*} [CommSemiring K] {ops : URAMOps K}
    {s : URAMStmt} {σ σ₁ σ₂ : URAMState K} {t₁ t₂ : ℕ}
    (h₁ : URAMExec ops s σ σ₁ t₁) (h₂ : URAMExec ops s σ σ₂ t₂) :
    σ₁ = σ₂ ∧ t₁ = t₂ := by
  induction h₁ generalizing σ₂ t₂ with
  | skip _ => cases h₂; exact ⟨rfl, rfl⟩
  | instr _ _ => cases h₂; exact ⟨rfl, rfl⟩
  | seq _ _ ih₁ ih₂ =>
    cases h₂ with
    | seq h₁' h₂' =>
      rcases ih₁ h₁' with ⟨rfl, rfl⟩
      rcases ih₂ h₂' with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
  | ifnz_true hr _ ih =>
    cases h₂ with
    | ifnz_true _ h' => rcases ih h' with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    | ifnz_false hr' _ => exact absurd hr' hr
  | ifnz_false hr _ ih =>
    cases h₂ with
    | ifnz_true hr' _ => exact absurd hr hr'
    | ifnz_false _ h' => rcases ih h' with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  | while_false hr =>
    cases h₂ with
    | while_false _ => exact ⟨rfl, rfl⟩
    | while_true hr' _ _ => exact absurd hr hr'
  | while_true hr _ _ ih₁ ih₂ =>
    cases h₂ with
    | while_false hr' => exact absurd hr' hr
    | while_true _ h₁' h₂' =>
      rcases ih₁ h₁' with ⟨rfl, rfl⟩
      rcases ih₂ h₂' with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩

/-- Natural-number banks written by an instruction. -/
@[expose] public def URAMInstr.writesNBank : URAMInstr → Finset ℕ
  | .nStore b _ _ => {b}
  | _ => ∅

/-- Semiring banks written by an instruction. -/
@[expose] public def URAMInstr.writesKBank : URAMInstr → Finset ℕ
  | .kStore b _ _ => {b}
  | _ => ∅

/-- Natural-number banks written by a `URAMStmt`. -/
@[expose] public def URAMStmt.writesNBank : URAMStmt → Finset ℕ
  | .skip => ∅
  | .instr i => i.writesNBank
  | .seq s₁ s₂ => s₁.writesNBank ∪ s₂.writesNBank
  | .ifnz _ s₁ s₂ => s₁.writesNBank ∪ s₂.writesNBank
  | .whileNz _ b => b.writesNBank

/-- Semiring banks written by a `URAMStmt`. -/
@[expose] public def URAMStmt.writesKBank : URAMStmt → Finset ℕ
  | .skip => ∅
  | .instr i => i.writesKBank
  | .seq s₁ s₂ => s₁.writesKBank ∪ s₂.writesKBank
  | .ifnz _ s₁ s₂ => s₁.writesKBank ∪ s₂.writesKBank
  | .whileNz _ b => b.writesKBank

/-- Frame theorem: any natural-number bank not in `s.writesNBank` is preserved by `URAMExec`. -/
public theorem URAMExec.nMem_preserved {K : Type*} [CommSemiring K] {ops : URAMOps K}
    {s : URAMStmt} {σ σ' : URAMState K} {t : ℕ} (h : URAMExec ops s σ σ' t)
    {b : ℕ} (hb : b ∉ s.writesNBank) : σ'.nMem b = σ.nMem b := by
  induction h with
  | skip _ => rfl
  | instr i σ =>
    cases i <;> simp only [URAMStmt.writesNBank, URAMInstr.writesNBank, Finset.mem_singleton] at hb
    all_goals try rfl
    · simp only [URAMInstr.step, URAMState.setNMem]
      exact Function.update_of_ne hb _ _
    · simp only [URAMInstr.step]; split_ifs <;> rfl
  | seq _ _ ih₁ ih₂ =>
    simp only [URAMStmt.writesNBank, Finset.mem_union, not_or] at hb
    exact (ih₂ hb.2).trans (ih₁ hb.1)
  | ifnz_true _ _ ih =>
    simp only [URAMStmt.writesNBank, Finset.mem_union, not_or] at hb
    exact ih hb.1
  | ifnz_false _ _ ih =>
    simp only [URAMStmt.writesNBank, Finset.mem_union, not_or] at hb
    exact ih hb.2
  | while_false _ => rfl
  | while_true _ _ _ ih₁ ih₂ =>
    exact (ih₂ hb).trans (ih₁ hb)

/-- Frame theorem: any semiring bank not in `s.writesKBank` is preserved by `URAMExec`. -/
public theorem URAMExec.kMem_preserved {K : Type*} [CommSemiring K] {ops : URAMOps K}
    {s : URAMStmt} {σ σ' : URAMState K} {t : ℕ} (h : URAMExec ops s σ σ' t)
    {b : ℕ} (hb : b ∉ s.writesKBank) : σ'.kMem b = σ.kMem b := by
  induction h with
  | skip _ => rfl
  | instr i σ =>
    cases i <;> simp only [URAMStmt.writesKBank, URAMInstr.writesKBank, Finset.mem_singleton] at hb
    all_goals try rfl
    · simp only [URAMInstr.step, URAMState.setKMem]
      exact Function.update_of_ne hb _ _
    · simp only [URAMInstr.step]; split_ifs <;> rfl
  | seq _ _ ih₁ ih₂ =>
    simp only [URAMStmt.writesKBank, Finset.mem_union, not_or] at hb
    exact (ih₂ hb.2).trans (ih₁ hb.1)
  | ifnz_true _ _ ih =>
    simp only [URAMStmt.writesKBank, Finset.mem_union, not_or] at hb
    exact ih hb.1
  | ifnz_false _ _ ih =>
    simp only [URAMStmt.writesKBank, Finset.mem_union, not_or] at hb
    exact ih hb.2
  | while_false _ => rfl
  | while_true _ _ _ ih₁ ih₂ =>
    exact (ih₂ hb).trans (ih₁ hb)

/-- Shift all memory bank indices in an instruction by `+ shiftB` and register indices by
`+ shiftR`. -/
@[expose] public def URAMInstr.shift (shiftR shiftB : ℕ) : URAMInstr → URAMInstr
  | .nConst d v => .nConst (d + shiftR) v
  | .nCopy d s => .nCopy (d + shiftR) (s + shiftR)
  | .nBin op d r₁ r₂ => .nBin op (d + shiftR) (r₁ + shiftR) (r₂ + shiftR)
  | .nLoad d b i => .nLoad (d + shiftR) (b + shiftB) (i + shiftR)
  | .nStore b i v => .nStore (b + shiftB) (i + shiftR) (v + shiftR)
  | .kZero d => .kZero (d + shiftR)
  | .kOne d => .kOne (d + shiftR)
  | .kCopy d s => .kCopy (d + shiftR) (s + shiftR)
  | .kAdd d r₁ r₂ => .kAdd (d + shiftR) (r₁ + shiftR) (r₂ + shiftR)
  | .kMul d r₁ r₂ => .kMul (d + shiftR) (r₁ + shiftR) (r₂ + shiftR)
  | .kIsZero d s => .kIsZero (d + shiftR) (s + shiftR)
  | .kLoad d b i => .kLoad (d + shiftR) (b + shiftB) (i + shiftR)
  | .kStore b i v => .kStore (b + shiftB) (i + shiftR) (v + shiftR)
  | .kNatCast d s => .kNatCast (d + shiftR) (s + shiftR)
  | .kExtra idx d r₁ r₂ => .kExtra idx (d + shiftR) (r₁ + shiftR) (r₂ + shiftR)

/-- Shift all register indices by `+ shiftR` and bank indices by `+ shiftB` in a `URAMStmt`. -/
@[expose] public def URAMStmt.shift (shiftR shiftB : ℕ) : URAMStmt → URAMStmt
  | .skip => .skip
  | .instr i => .instr (i.shift shiftR shiftB)
  | .seq s₁ s₂ => .seq (s₁.shift shiftR shiftB) (s₂.shift shiftR shiftB)
  | .ifnz r s₁ s₂ => .ifnz (r + shiftR) (s₁.shift shiftR shiftB) (s₂.shift shiftR shiftB)
  | .whileNz r b => .whileNz (r + shiftR) (b.shift shiftR shiftB)

public theorem URAMStmt.shift_valid {K : Type*} [CommSemiring K] {ops : URAMOps K}
    (shiftR shiftB : ℕ) {s : URAMStmt} (h : s.Valid ops) : (s.shift shiftR shiftB).Valid ops := by
  induction s with
  | skip => trivial
  | instr i => cases i <;> exact h
  | seq _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | ifnz _ _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | whileNz _ _ ih => exact ih h

/-- View of `σ` shifted by register offset `shiftR` and bank offset `shiftB`. -/
@[expose] public def URAMState.shiftedView {K : Type*} (shiftR shiftB : ℕ) (σ : URAMState K) :
    URAMState K where
  nReg r := σ.nReg (r + shiftR)
  kReg r := σ.kReg (r + shiftR)
  nMem b a := σ.nMem (b + shiftB) a
  kMem b a := σ.kMem (b + shiftB) a

/-- Recombine the untouched lower registers/banks of `σ` with an updated shifted view `τ`. -/
@[expose] public def URAMState.spliceShift {K : Type*} (shiftR shiftB : ℕ)
    (σ τ : URAMState K) : URAMState K where
  nReg r := if r < shiftR then σ.nReg r else τ.nReg (r - shiftR)
  kReg r := if r < shiftR then σ.kReg r else τ.kReg (r - shiftR)
  nMem b a := if b < shiftB then σ.nMem b a else τ.nMem (b - shiftB) a
  kMem b a := if b < shiftB then σ.kMem b a else τ.kMem (b - shiftB) a

private theorem spliceShift_shiftedView {K : Type*} (shiftR shiftB : ℕ) (σ : URAMState K) :
    σ.spliceShift shiftR shiftB (σ.shiftedView shiftR shiftB) = σ := by
  ext r <;> simp only [URAMState.spliceShift, URAMState.shiftedView]
  · split_ifs with h; · rfl
    · congr 1; omega
  · split_ifs with h; · rfl
    · congr 1; omega
  · split_ifs with h; · rfl
    · rw [Nat.sub_add_cancel (by omega)]
  · split_ifs with h; · rfl
    · rw [Nat.sub_add_cancel (by omega)]

private theorem spliceShift_idem {K : Type*} (shiftR shiftB : ℕ) (σ τ₁ τ₂ : URAMState K) :
    (σ.spliceShift shiftR shiftB τ₁).spliceShift shiftR shiftB τ₂ =
      σ.spliceShift shiftR shiftB τ₂ := by
  ext r <;> simp only [URAMState.spliceShift] <;> split_ifs <;> rfl

private theorem spliceShift_nReg_add {K : Type*} (shiftR shiftB : ℕ) (σ τ : URAMState K) (r : ℕ) :
    (σ.spliceShift shiftR shiftB τ).nReg (r + shiftR) = τ.nReg r := by
  simp only [URAMState.spliceShift]
  have h : ¬ r + shiftR < shiftR := by omega
  simp [h]

private theorem spliceShift_kReg_add {K : Type*} (shiftR shiftB : ℕ) (σ τ : URAMState K) (r : ℕ) :
    (σ.spliceShift shiftR shiftB τ).kReg (r + shiftR) = τ.kReg r := by
  simp only [URAMState.spliceShift]
  have h : ¬ r + shiftR < shiftR := by omega
  simp [h]

private theorem spliceShift_nMem_add {K : Type*} (shiftR shiftB : ℕ) (σ τ : URAMState K)
    (b a : ℕ) :
    (σ.spliceShift shiftR shiftB τ).nMem (b + shiftB) a = τ.nMem b a := by
  simp only [URAMState.spliceShift]
  have h : ¬ b + shiftB < shiftB := by omega
  simp [h]

private theorem spliceShift_kMem_add {K : Type*} (shiftR shiftB : ℕ) (σ τ : URAMState K)
    (b a : ℕ) :
    (σ.spliceShift shiftR shiftB τ).kMem (b + shiftB) a = τ.kMem b a := by
  simp only [URAMState.spliceShift]
  have h : ¬ b + shiftB < shiftB := by omega
  simp [h]

private theorem spliceShift_setNReg {K : Type*} (shiftR shiftB : ℕ) (σ τ : URAMState K)
    (d v : ℕ) :
    (σ.spliceShift shiftR shiftB τ).setNReg (d + shiftR) v =
      σ.spliceShift shiftR shiftB (τ.setNReg d v) := by
  ext r
  · simp only [URAMState.setNReg, URAMState.spliceShift, Function.update]
    by_cases h1 : r = d + shiftR
    · subst h1
      have hlt : ¬ d + shiftR < shiftR := by omega
      simp [hlt]
    · by_cases hlt : r < shiftR
      · simp [h1, hlt]
      · have hne : r - shiftR ≠ d := by omega
        simp [h1, hlt, hne]
  · rfl
  · rfl
  · rfl

private theorem spliceShift_setKReg {K : Type*} (shiftR shiftB : ℕ) (σ τ : URAMState K)
    (d : ℕ) (v : K) :
    (σ.spliceShift shiftR shiftB τ).setKReg (d + shiftR) v =
      σ.spliceShift shiftR shiftB (τ.setKReg d v) := by
  ext r
  · rfl
  · simp only [URAMState.setKReg, URAMState.spliceShift, Function.update]
    by_cases h1 : r = d + shiftR
    · subst h1
      have hlt : ¬ d + shiftR < shiftR := by omega
      simp [hlt]
    · by_cases hlt : r < shiftR
      · simp [h1, hlt]
      · have hne : r - shiftR ≠ d := by omega
        simp [h1, hlt, hne]
  · rfl
  · rfl

private theorem spliceShift_setNMem {K : Type*} (shiftR shiftB : ℕ) (σ τ : URAMState K)
    (b a v : ℕ) :
    (σ.spliceShift shiftR shiftB τ).setNMem (b + shiftB) a v =
      σ.spliceShift shiftR shiftB (τ.setNMem b a v) := by
  ext x y
  · rfl
  · rfl
  · simp only [URAMState.setNMem, URAMState.spliceShift, Function.update]
    by_cases h1 : x = b + shiftB
    · subst h1
      have hlt : ¬ b + shiftB < shiftB := by omega
      by_cases ha : y = a <;> simp [hlt, ha]
    · by_cases hlt : x < shiftB
      · simp [h1, hlt]
      · have hne : x - shiftB ≠ b := by omega
        simp [h1, hlt, hne]
  · rfl

private theorem spliceShift_setKMem {K : Type*} (shiftR shiftB : ℕ) (σ τ : URAMState K)
    (b a : ℕ) (v : K) :
    (σ.spliceShift shiftR shiftB τ).setKMem (b + shiftB) a v =
      σ.spliceShift shiftR shiftB (τ.setKMem b a v) := by
  ext x y
  · rfl
  · rfl
  · rfl
  · simp only [URAMState.setKMem, URAMState.spliceShift, Function.update]
    by_cases h1 : x = b + shiftB
    · subst h1
      have hlt : ¬ b + shiftB < shiftB := by omega
      by_cases ha : y = a <;> simp [hlt, ha]
    · by_cases hlt : x < shiftB
      · simp [h1, hlt]
      · have hne : x - shiftB ≠ b := by omega
        simp [h1, hlt, hne]

/-- Simulation theorem for shifted programs: executing `s.shift shiftR shiftB` on a spliced state
`σ.spliceShift shiftR shiftB τ` executes `s` on `τ` in the exact same number of steps while
leaving all registers `< shiftR` and all banks `< shiftB` completely untouched. -/
public theorem URAMExec.shift {K : Type*} [CommSemiring K] {ops : URAMOps K}
    (shiftR shiftB : ℕ) {s : URAMStmt} {τ τ' : URAMState K} {t : ℕ}
    (h : URAMExec ops s τ τ' t) (σ : URAMState K) :
    URAMExec ops (s.shift shiftR shiftB)
      (σ.spliceShift shiftR shiftB τ) (σ.spliceShift shiftR shiftB τ') t := by
  induction h with
  | skip _ => exact .skip _
  | instr i τ =>
    have hstep : (i.shift shiftR shiftB).step ops (σ.spliceShift shiftR shiftB τ) =
        σ.spliceShift shiftR shiftB (i.step ops τ) := by
      cases i with
      | nConst d v => exact spliceShift_setNReg shiftR shiftB σ τ d v
      | nCopy d src =>
        simp only [URAMInstr.shift, URAMInstr.step, spliceShift_nReg_add]
        exact spliceShift_setNReg shiftR shiftB σ τ d _
      | nBin op d r₁ r₂ =>
        simp only [URAMInstr.shift, URAMInstr.step, spliceShift_nReg_add]
        exact spliceShift_setNReg shiftR shiftB σ τ d _
      | nLoad d b idx =>
        simp only [URAMInstr.shift, URAMInstr.step, spliceShift_nReg_add, spliceShift_nMem_add]
        exact spliceShift_setNReg shiftR shiftB σ τ d _
      | nStore b idx val =>
        simp only [URAMInstr.shift, URAMInstr.step, spliceShift_nReg_add]
        exact spliceShift_setNMem shiftR shiftB σ τ b _ _
      | kZero d => exact spliceShift_setKReg shiftR shiftB σ τ d 0
      | kOne d => exact spliceShift_setKReg shiftR shiftB σ τ d 1
      | kCopy d src =>
        simp only [URAMInstr.shift, URAMInstr.step, spliceShift_kReg_add]
        exact spliceShift_setKReg shiftR shiftB σ τ d _
      | kAdd d r₁ r₂ =>
        simp only [URAMInstr.shift, URAMInstr.step, spliceShift_kReg_add]
        exact spliceShift_setKReg shiftR shiftB σ τ d _
      | kMul d r₁ r₂ =>
        simp only [URAMInstr.shift, URAMInstr.step, spliceShift_kReg_add]
        exact spliceShift_setKReg shiftR shiftB σ τ d _
      | kIsZero d src =>
        classical
        simp only [URAMInstr.shift, URAMInstr.step, spliceShift_kReg_add]
        exact spliceShift_setNReg shiftR shiftB σ τ d _
      | kLoad d b idx =>
        simp only [URAMInstr.shift, URAMInstr.step, spliceShift_nReg_add, spliceShift_kMem_add]
        exact spliceShift_setKReg shiftR shiftB σ τ d _
      | kStore b idx val =>
        simp only [URAMInstr.shift, URAMInstr.step, spliceShift_nReg_add, spliceShift_kReg_add]
        exact spliceShift_setKMem shiftR shiftB σ τ b _ _
      | kNatCast d src =>
        simp only [URAMInstr.shift, URAMInstr.step, spliceShift_nReg_add]
        exact spliceShift_setKReg shiftR shiftB σ τ d _
      | kExtra idx d r₁ r₂ =>
        simp only [URAMInstr.shift, URAMInstr.step, spliceShift_kReg_add]
        split_ifs
        · exact spliceShift_setKReg shiftR shiftB σ τ d _
        · rfl
    rw [← hstep]; exact .instr _ _
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | ifnz_true hr _ ih => exact .ifnz_true (by rw [spliceShift_nReg_add]; exact hr) ih
  | ifnz_false hr _ ih => exact .ifnz_false (by rw [spliceShift_nReg_add]; exact hr) ih
  | while_false hr => exact .while_false (by rw [spliceShift_nReg_add]; exact hr)
  | while_true hr _ _ ih₁ ih₂ =>
    exact .while_true (by rw [spliceShift_nReg_add]; exact hr) ih₁ ih₂

/-- Corollary: running `s.shift shiftR shiftB` from any state `σ` executes `s` on
`σ.shiftedView shiftR shiftB` and splices the result back onto `σ`. -/
public theorem URAMExec.shift_from {K : Type*} [CommSemiring K] {ops : URAMOps K}
    (shiftR shiftB : ℕ) {s : URAMStmt} {σ τ' : URAMState K} {t : ℕ}
    (h : URAMExec ops s (σ.shiftedView shiftR shiftB) τ' t) :
    URAMExec ops (s.shift shiftR shiftB) σ (σ.spliceShift shiftR shiftB τ') t := by
  have h' := h.shift shiftR shiftB σ
  rwa [spliceShift_shiftedView] at h'

/-! ## 2. Collision-Free Cantor Tuple Encoding on `URAM` -/

/-- Cantor pairing function `(a + b) * (a + b + 1) / 2 + b`. -/
@[expose] public def cantorPair (a b : ℕ) : ℕ :=
  (a + b) * (a + b + 1) / 2 + b

/-- Injectivity of `cantorPair`. -/
public theorem cantorPair_injective : Function.Injective (Function.uncurry cantorPair) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  simp only [Function.uncurry, cantorPair] at h
  have htri : ∀ n : ℕ, 2 * (n * (n + 1) / 2) = n * (n + 1) := fun n => by
    refine Nat.mul_div_cancel' ?_
    induction n with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      rcases ih with ⟨m, hm⟩
      refine ⟨m + k + 1, ?_⟩; nlinarith
  have hsum : a₁ + b₁ = a₂ + b₂ := by
    by_contra hne
    have h2 : 2 * ((a₁ + b₁) * (a₁ + b₁ + 1) / 2 + b₁) =
        2 * ((a₂ + b₂) * (a₂ + b₂ + 1) / 2 + b₂) := congrArg (2 * ·) h
    rw [Nat.left_distrib 2, Nat.left_distrib 2, htri, htri] at h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : a₁ + b₁ + 1 ≤ a₂ + b₂ := hlt
      nlinarith
    · have hle : a₂ + b₂ + 1 ≤ a₁ + b₁ := hgt
      nlinarith
  have hb : b₁ = b₂ := by rw [hsum] at h; omega
  have ha : a₁ = a₂ := by omega
  exact Prod.ext ha hb

/-- Recursive injective encoding of `k`-tuples of natural numbers into `ℕ`. -/
@[expose] public def encodeTuple : ∀ {k : ℕ}, (Fin k → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, t => cantorPair (t 0) (encodeTuple (fun i => t i.succ))

/-- `encodeTuple` is injective for every arity `k`. -/
public theorem encodeTuple_injective (k : ℕ) : Function.Injective (@encodeTuple k) := by
  induction k with
  | zero => intro t₁ t₂ _; funext i; exact i.elim0
  | succ k ih =>
    intro t₁ t₂ h
    have hpair : (t₁ 0, encodeTuple (fun i : Fin k => t₁ i.succ)) =
        (t₂ 0, encodeTuple (fun i : Fin k => t₂ i.succ)) := cantorPair_injective h
    have h0 : t₁ 0 = t₂ 0 := congrArg Prod.fst hpair
    have htail : (fun i : Fin k => t₁ i.succ) = (fun i : Fin k => t₂ i.succ) :=
      ih (congrArg Prod.snd hpair)
    funext i
    cases i using Fin.cases with
    | zero => exact h0
    | succ j => exact congrFun htail j

/-- `encodeTuple` for `ℕ+`-valued tuples. -/
@[expose] public def encodePNatTuple {k : ℕ} (t : Fin k → ℕ+) : ℕ :=
  encodeTuple (fun i => (t i).val)

public theorem encodePNatTuple_injective (k : ℕ) : Function.Injective (@encodePNatTuple k) := by
  intro t₁ t₂ h
  have h' := encodeTuple_injective k h
  funext i; exact PNat.eq (congrFun h' i)

/-- A 7-instruction `URAM` routine computing `cantorPair (nReg r₁) (nReg r₂)` into `dst`,
using scratch registers `t₁, t₂` (assumed pairwise distinct from `r₁, r₂` as needed). -/
@[expose] public def progCantorPair (dst r₁ r₂ t₁ t₂ : ℕ) : URAMStmt :=
  URAMStmt.seqList [
    .instr (.nBin .add t₁ r₁ r₂),      -- t₁ := a + b
    .instr (.nConst t₂ 1),             -- t₂ := 1
    .instr (.nBin .add t₂ t₁ t₂),      -- t₂ := a + b + 1
    .instr (.nBin .mul t₁ t₁ t₂),      -- t₁ := (a + b) * (a + b + 1)
    .instr (.nConst t₂ 2),             -- t₂ := 2
    .instr (.nBin .div t₁ t₁ t₂),      -- t₁ := (a + b) * (a + b + 1) / 2
    .instr (.nBin .add dst t₁ r₂)      -- dst := t₁ + b
  ]

public theorem progCantorPair_valid {K : Type*} [CommSemiring K] (ops : URAMOps K)
    (dst r₁ r₂ t₁ t₂ : ℕ) : (progCantorPair dst r₁ r₂ t₁ t₂).Valid ops :=
  URAMStmt.seqList_valid ops fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

/-- Exact specification of `progCantorPair`: runs in 7 steps and stores `cantorPair` in `dst`. -/
public theorem progCantorPair_exec {K : Type*} [CommSemiring K] (ops : URAMOps K)
    {dst r₁ r₂ t₁ t₂ : ℕ} (h12 : t₁ ≠ t₂) (h1r₂ : t₁ ≠ r₂) (h2r₂ : t₂ ≠ r₂) (σ : URAMState K) :
    ∃ σ', URAMExec ops (progCantorPair dst r₁ r₂ t₁ t₂) σ σ' 7 ∧
      σ'.nReg dst = cantorPair (σ.nReg r₁) (σ.nReg r₂) ∧
      σ'.nMem = σ.nMem ∧ σ'.kMem = σ.kMem ∧ σ'.kReg = σ.kReg ∧
      ∀ r, r ≠ dst → r ≠ t₁ → r ≠ t₂ → σ'.nReg r = σ.nReg r := by
  let σ₁ := (URAMInstr.nBin .add t₁ r₁ r₂).step ops σ
  let σ₂ := (URAMInstr.nConst t₂ 1).step ops σ₁
  let σ₃ := (URAMInstr.nBin .add t₂ t₁ t₂).step ops σ₂
  let σ₄ := (URAMInstr.nBin .mul t₁ t₁ t₂).step ops σ₃
  let σ₅ := (URAMInstr.nConst t₂ 2).step ops σ₄
  let σ₆ := (URAMInstr.nBin .div t₁ t₁ t₂).step ops σ₅
  let σ₇ := (URAMInstr.nBin .add dst t₁ r₂).step ops σ₆
  refine ⟨σ₇, ?_, ?_, rfl, rfl, rfl, ?_⟩
  · exact .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
      (.seq (.instr _ _) (.seq (.instr _ _) (.instr _ _))))))
  · simp only [σ₇, σ₆, σ₅, σ₄, σ₃, σ₂, σ₁, URAMInstr.step, URAMState.setNReg, NBinOp.eval,
      Function.update_self, Function.update_of_ne h12,
      Function.update_of_ne h1r₂.symm, Function.update_of_ne h2r₂.symm, cantorPair]
  · intro r hrd hrt₁ hrt₂
    simp only [σ₇, σ₆, σ₅, σ₄, σ₃, σ₂, σ₁, URAMInstr.step, URAMState.setNReg,
      Function.update_of_ne hrd, Function.update_of_ne hrt₁, Function.update_of_ne hrt₂]

/-! ## 3. Growth Bound Without `natCast` Over `ℕ` -/

/-- All semiring registers and memory cells of `σ : URAMState ℕ` are bounded by `M`. -/
@[expose] public def KBounded (σ : URAMState ℕ) (M : ℕ) : Prop :=
  (∀ r, σ.kReg r ≤ M) ∧ (∀ b a, σ.kMem b a ≤ M)

private theorem kBounded_mono {σ : URAMState ℕ} {M₁ M₂ : ℕ}
    (h : KBounded σ M₁) (hle : M₁ ≤ M₂) : KBounded σ M₂ :=
  ⟨fun r => le_trans (h.1 r) hle, fun b a => le_trans (h.2 b a) hle⟩

private theorem step_noNatCast_growth {i : URAMInstr} (hv : i.Valid (URAMOps.noNatCast ℕ))
    {σ : URAMState ℕ} {M : ℕ} (hM : 2 ≤ M) (hb : KBounded σ M) :
    KBounded (i.step (URAMOps.noNatCast ℕ) σ) (M ^ 2) := by
  have hle : M ≤ M ^ 2 := by nlinarith
  have h1le : 1 ≤ M ^ 2 := by nlinarith
  cases i with
  | nConst _ _ | nCopy _ _ | nBin _ _ _ _ | nLoad _ _ _ | nStore _ _ _ | kIsZero _ _ =>
    exact kBounded_mono hb hle
  | kZero dst =>
    refine ⟨fun r => ?_, fun b a => le_trans (hb.2 b a) hle⟩
    by_cases hr : r = dst
    · subst hr; simp [URAMInstr.step, URAMState.setKReg]
    · simp only [URAMInstr.step, URAMState.setKReg, Function.update_of_ne hr]
      exact le_trans (hb.1 r) hle
  | kOne dst =>
    refine ⟨fun r => ?_, fun b a => le_trans (hb.2 b a) hle⟩
    by_cases hr : r = dst
    · subst hr; simp only [URAMInstr.step, URAMState.setKReg, Function.update_self]; exact h1le
    · simp only [URAMInstr.step, URAMState.setKReg, Function.update_of_ne hr]
      exact le_trans (hb.1 r) hle
  | kCopy dst src =>
    refine ⟨fun r => ?_, fun b a => le_trans (hb.2 b a) hle⟩
    by_cases hr : r = dst
    · subst hr; simp only [URAMInstr.step, URAMState.setKReg, Function.update_self]
      exact le_trans (hb.1 src) hle
    · simp only [URAMInstr.step, URAMState.setKReg, Function.update_of_ne hr]
      exact le_trans (hb.1 r) hle
  | kAdd dst r₁ r₂ =>
    refine ⟨fun r => ?_, fun b a => le_trans (hb.2 b a) hle⟩
    by_cases hr : r = dst
    · subst hr; simp only [URAMInstr.step, URAMState.setKReg, Function.update_self]
      have := hb.1 r₁; have := hb.1 r₂; nlinarith
    · simp only [URAMInstr.step, URAMState.setKReg, Function.update_of_ne hr]
      exact le_trans (hb.1 r) hle
  | kMul dst r₁ r₂ =>
    refine ⟨fun r => ?_, fun b a => le_trans (hb.2 b a) hle⟩
    by_cases hr : r = dst
    · subst hr; simp only [URAMInstr.step, URAMState.setKReg, Function.update_self]
      have := hb.1 r₁; have := hb.1 r₂; nlinarith
    · simp only [URAMInstr.step, URAMState.setKReg, Function.update_of_ne hr]
      exact le_trans (hb.1 r) hle
  | kLoad dst b idx =>
    refine ⟨fun r => ?_, fun b' a => le_trans (hb.2 b' a) hle⟩
    by_cases hr : r = dst
    · subst hr; simp only [URAMInstr.step, URAMState.setKReg, Function.update_self]
      exact le_trans (hb.2 b _) hle
    · simp only [URAMInstr.step, URAMState.setKReg, Function.update_of_ne hr]
      exact le_trans (hb.1 r) hle
  | kStore b idx val =>
    refine ⟨fun r => le_trans (hb.1 r) hle, fun b' a => ?_⟩
    by_cases hb' : b' = b
    · subst hb'
      by_cases ha : a = σ.nReg idx
      · subst ha; simp only [URAMInstr.step, URAMState.setKMem, Function.update_self]
        exact le_trans (hb.1 val) hle
      · simp only [URAMInstr.step, URAMState.setKMem, Function.update_self,
          Function.update_of_ne ha]
        exact le_trans (hb.2 b' a) hle
    · simp only [URAMInstr.step, URAMState.setKMem, Function.update_of_ne hb']
      exact le_trans (hb.2 b' a) hle
  | kNatCast _ _ => simp [URAMInstr.Valid, URAMOps.noNatCast] at hv
  | kExtra idx _ _ _ => simp [URAMInstr.Valid, URAMOps.noNatCast] at hv

/-- **Doubly-exponential growth bound for `URAM` without `natCast` over `ℕ`**:
If a valid program over `URAMOps.noNatCast ℕ` starts from a state with all `ℕ`-semiring values
`≤ M` (`M ≥ 2`) and executes in `T` steps, then every `ℕ`-semiring value in the final state is
at most `M ^ (2 ^ T)`. -/
public theorem uram_noNatCast_growth_bound {s : URAMStmt} (hv : s.Valid (URAMOps.noNatCast ℕ))
    {σ σ' : URAMState ℕ} {T : ℕ} (h : URAMExec (URAMOps.noNatCast ℕ) s σ σ' T)
    {M : ℕ} (hM : 2 ≤ M) (hb : KBounded σ M) :
    KBounded σ' (M ^ (2 ^ T)) := by
  induction h generalizing M with
  | skip _ => simpa using hb
  | instr i σ => simpa using step_noNatCast_growth hv hM hb
  | @seq _ _ _ _ _ t₁ t₂ _ _ ih₁ ih₂ =>
    have h1 := ih₁ hv.1 hM hb
    have hM1 : 2 ≤ M ^ (2 ^ t₁) := le_trans hM (Nat.le_self_pow (pow_ne_zero t₁ (by omega)) M)
    have h2 := ih₂ hv.2 hM1 h1
    simpa [← pow_mul, ← pow_add] using h2
  | @ifnz_true _ _ _ _ _ t _ _ ih =>
    have h1 := ih hv.1 hM hb
    refine kBounded_mono h1 (Nat.pow_le_pow_right (by omega) ?_)
    exact Nat.pow_le_pow_right (by omega) (Nat.le_succ t)
  | @ifnz_false _ _ _ _ _ t _ _ ih =>
    have h1 := ih hv.2 hM hb
    refine kBounded_mono h1 (Nat.pow_le_pow_right (by omega) ?_)
    exact Nat.pow_le_pow_right (by omega) (Nat.le_succ t)
  | while_false _ =>
    refine kBounded_mono hb ?_
    have : M ^ 1 ≤ M ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using this
  | @while_true _ _ _ _ _ t₁ t₂ _ _ _ ih₁ ih₂ =>
    have h1 := ih₁ hv hM hb
    have hM1 : 2 ≤ M ^ (2 ^ t₁) := le_trans hM (Nat.le_self_pow (pow_ne_zero t₁ (by omega)) M)
    have h2 := ih₂ hv hM1 h1
    rw [← pow_mul, ← pow_add] at h2
    refine kBounded_mono h2 (Nat.pow_le_pow_right (by omega) ?_)
    exact Nat.pow_le_pow_right (by omega) (Nat.le_succ (t₁ + t₂))

/-! ## 4. Public Semantic API Lemmas -/

public theorem URAMOps.withSub_eq (K : Type*) [CommSemiring K] [Sub K] :
    URAMOps.withSub K = { allowNatCast := true, extraBin := [(· - ·)] } := rfl

public theorem URAMState.setNReg_eq {K : Type*} (σ : URAMState K) (r v : ℕ) :
    σ.setNReg r v = { σ with nReg := Function.update σ.nReg r v } := rfl

public theorem URAMState.setKReg_eq {K : Type*} (σ : URAMState K) (r : ℕ) (v : K) :
    σ.setKReg r v = { σ with kReg := Function.update σ.kReg r v } := rfl

public theorem URAMState.setNMem_eq {K : Type*} (σ : URAMState K) (b a v : ℕ) :
    σ.setNMem b a v =
      { σ with nMem := Function.update σ.nMem b (Function.update (σ.nMem b) a v) } := rfl

public theorem URAMState.setKMem_eq {K : Type*} (σ : URAMState K) (b a : ℕ) (v : K) :
    σ.setKMem b a v =
      { σ with kMem := Function.update σ.kMem b (Function.update (σ.kMem b) a v) } := rfl

public theorem URAMState.shiftedView_eq {K : Type*} (shiftR shiftB : ℕ) (σ : URAMState K) :
    σ.shiftedView shiftR shiftB =
      { nReg := fun r => σ.nReg (r + shiftR)
        kReg := fun r => σ.kReg (r + shiftR)
        nMem := fun b a => σ.nMem (b + shiftB) a
        kMem := fun b a => σ.kMem (b + shiftB) a } := rfl

public theorem URAMState.spliceShift_eq {K : Type*} (shiftR shiftB : ℕ) (σ τ : URAMState K) :
    σ.spliceShift shiftR shiftB τ =
      { nReg := fun r => if r < shiftR then σ.nReg r else τ.nReg (r - shiftR)
        kReg := fun r => if r < shiftR then σ.kReg r else τ.kReg (r - shiftR)
        nMem := fun b a => if b < shiftB then σ.nMem b a else τ.nMem (b - shiftB) a
        kMem := fun b a => if b < shiftB then σ.kMem b a else τ.kMem (b - shiftB) a } := rfl

public theorem NBinOp.eval_eq (op : NBinOp) (a b : ℕ) :
    op.eval a b = match op with
      | .add => a + b
      | .sub => a - b
      | .mul => a * b
      | .div => a / b
      | .mod => a % b
      | .eq => if a = b then 1 else 0
      | .lt => if a < b then 1 else 0
      | .le => if a ≤ b then 1 else 0
      | .min => Nat.min a b := by
  cases op <;> rfl

@[simp] public theorem URAMStmt.seqList_nil : URAMStmt.seqList [] = .skip := rfl
@[simp] public theorem URAMStmt.seqList_singleton (s : URAMStmt) : URAMStmt.seqList [s] = s := rfl
@[simp] public theorem URAMStmt.seqList_cons_cons (s₁ s₂ : URAMStmt) (ss : List URAMStmt) :
    URAMStmt.seqList (s₁ :: s₂ :: ss) = .seq s₁ (URAMStmt.seqList (s₂ :: ss)) := rfl

public theorem URAMInstr.Valid_eq {K : Type*} [CommSemiring K] (ops : URAMOps K) (i : URAMInstr) :
    i.Valid ops = match i with
      | .kNatCast _ _ => ops.allowNatCast = true
      | .kExtra idx _ _ _ => idx < ops.extraBin.length
      | _ => True := by
  cases i <;> rfl

@[simp] public theorem URAMStmt.Valid_skip {K : Type*} [CommSemiring K] (ops : URAMOps K) :
    URAMStmt.skip.Valid ops = True := rfl
@[simp] public theorem URAMStmt.Valid_instr {K : Type*} [CommSemiring K] (ops : URAMOps K)
    (i : URAMInstr) : (URAMStmt.instr i).Valid ops = i.Valid ops := rfl
@[simp] public theorem URAMStmt.Valid_seq {K : Type*} [CommSemiring K] (ops : URAMOps K)
    (s₁ s₂ : URAMStmt) : (URAMStmt.seq s₁ s₂).Valid ops = (s₁.Valid ops ∧ s₂.Valid ops) := rfl
@[simp] public theorem URAMStmt.Valid_ifnz {K : Type*} [CommSemiring K] (ops : URAMOps K) (r : ℕ)
    (s₁ s₂ : URAMStmt) :
    (URAMStmt.ifnz r s₁ s₂).Valid ops = (s₁.Valid ops ∧ s₂.Valid ops) := rfl
@[simp] public theorem URAMStmt.Valid_whileNz {K : Type*} [CommSemiring K] (ops : URAMOps K) (r : ℕ)
    (b : URAMStmt) : (URAMStmt.whileNz r b).Valid ops = b.Valid ops := rfl

public theorem URAMInstr.step_eq {K : Type*} [CommSemiring K] (ops : URAMOps K) (i : URAMInstr)
    (σ : URAMState K) :
    i.step ops σ = match i with
      | .nConst dst val => σ.setNReg dst val
      | .nCopy dst src => σ.setNReg dst (σ.nReg src)
      | .nBin op dst r₁ r₂ => σ.setNReg dst (op.eval (σ.nReg r₁) (σ.nReg r₂))
      | .nLoad dst b rIdx => σ.setNReg dst (σ.nMem b (σ.nReg rIdx))
      | .nStore b rIdx rVal => σ.setNMem b (σ.nReg rIdx) (σ.nReg rVal)
      | .kZero dst => σ.setKReg dst 0
      | .kOne dst => σ.setKReg dst 1
      | .kCopy dst src => σ.setKReg dst (σ.kReg src)
      | .kAdd dst r₁ r₂ => σ.setKReg dst (σ.kReg r₁ + σ.kReg r₂)
      | .kMul dst r₁ r₂ => σ.setKReg dst (σ.kReg r₁ * σ.kReg r₂)
      | .kIsZero nDst kSrc =>
        σ.setNReg nDst (@ite _ (σ.kReg kSrc = 0) (Classical.propDecidable _) 1 0)
      | .kLoad dst b rIdx => σ.setKReg dst (σ.kMem b (σ.nReg rIdx))
      | .kStore b rIdx rVal => σ.setKMem b (σ.nReg rIdx) (σ.kReg rVal)
      | .kNatCast kDst nSrc => σ.setKReg kDst (σ.nReg nSrc : K)
      | .kExtra idx dst r₁ r₂ =>
        if h : idx < ops.extraBin.length then
          σ.setKReg dst ((ops.extraBin[idx]'h) (σ.kReg r₁) (σ.kReg r₂))
        else σ := rfl

public theorem URAMInstr.writesNBank_eq (i : URAMInstr) :
    i.writesNBank = match i with | .nStore b _ _ => {b} | _ => ∅ := by
  cases i <;> rfl

public theorem URAMInstr.writesKBank_eq (i : URAMInstr) :
    i.writesKBank = match i with | .kStore b _ _ => {b} | _ => ∅ := by
  cases i <;> rfl

@[simp] public theorem URAMStmt.writesNBank_skip : URAMStmt.skip.writesNBank = ∅ := rfl
@[simp] public theorem URAMStmt.writesNBank_instr (i : URAMInstr) :
    (URAMStmt.instr i).writesNBank = i.writesNBank := rfl
@[simp] public theorem URAMStmt.writesNBank_seq (s₁ s₂ : URAMStmt) :
    (URAMStmt.seq s₁ s₂).writesNBank = s₁.writesNBank ∪ s₂.writesNBank := rfl
@[simp] public theorem URAMStmt.writesNBank_ifnz (r : ℕ) (s₁ s₂ : URAMStmt) :
    (URAMStmt.ifnz r s₁ s₂).writesNBank = s₁.writesNBank ∪ s₂.writesNBank := rfl
@[simp] public theorem URAMStmt.writesNBank_whileNz (r : ℕ) (b : URAMStmt) :
    (URAMStmt.whileNz r b).writesNBank = b.writesNBank := rfl

@[simp] public theorem URAMStmt.writesKBank_skip : URAMStmt.skip.writesKBank = ∅ := rfl
@[simp] public theorem URAMStmt.writesKBank_instr (i : URAMInstr) :
    (URAMStmt.instr i).writesKBank = i.writesKBank := rfl
@[simp] public theorem URAMStmt.writesKBank_seq (s₁ s₂ : URAMStmt) :
    (URAMStmt.seq s₁ s₂).writesKBank = s₁.writesKBank ∪ s₂.writesKBank := rfl
@[simp] public theorem URAMStmt.writesKBank_ifnz (r : ℕ) (s₁ s₂ : URAMStmt) :
    (URAMStmt.ifnz r s₁ s₂).writesKBank = s₁.writesKBank ∪ s₂.writesKBank := rfl
@[simp] public theorem URAMStmt.writesKBank_whileNz (r : ℕ) (b : URAMStmt) :
    (URAMStmt.whileNz r b).writesKBank = b.writesKBank := rfl

public theorem URAMInstr.shift_eq (shiftR shiftB : ℕ) (i : URAMInstr) :
    i.shift shiftR shiftB = match i with
      | .nConst d v => .nConst (d + shiftR) v
      | .nCopy d s => .nCopy (d + shiftR) (s + shiftR)
      | .nBin op d r₁ r₂ => .nBin op (d + shiftR) (r₁ + shiftR) (r₂ + shiftR)
      | .nLoad d b i => .nLoad (d + shiftR) (b + shiftB) (i + shiftR)
      | .nStore b i v => .nStore (b + shiftB) (i + shiftR) (v + shiftR)
      | .kZero d => .kZero (d + shiftR)
      | .kOne d => .kOne (d + shiftR)
      | .kCopy d s => .kCopy (d + shiftR) (s + shiftR)
      | .kAdd d r₁ r₂ => .kAdd (d + shiftR) (r₁ + shiftR) (r₂ + shiftR)
      | .kMul d r₁ r₂ => .kMul (d + shiftR) (r₁ + shiftR) (r₂ + shiftR)
      | .kIsZero d s => .kIsZero (d + shiftR) (s + shiftR)
      | .kLoad d b i => .kLoad (d + shiftR) (b + shiftB) (i + shiftR)
      | .kStore b i v => .kStore (b + shiftB) (i + shiftR) (v + shiftR)
      | .kNatCast d s => .kNatCast (d + shiftR) (s + shiftR)
      | .kExtra idx d r₁ r₂ => .kExtra idx (d + shiftR) (r₁ + shiftR) (r₂ + shiftR) := by
  cases i <;> rfl

@[simp] public theorem URAMStmt.shift_skip (shiftR shiftB : ℕ) :
    URAMStmt.skip.shift shiftR shiftB = .skip := rfl
@[simp] public theorem URAMStmt.shift_instr (shiftR shiftB : ℕ) (i : URAMInstr) :
    (URAMStmt.instr i).shift shiftR shiftB = .instr (i.shift shiftR shiftB) := rfl
@[simp] public theorem URAMStmt.shift_seq (shiftR shiftB : ℕ) (s₁ s₂ : URAMStmt) :
    (URAMStmt.seq s₁ s₂).shift shiftR shiftB =
      .seq (s₁.shift shiftR shiftB) (s₂.shift shiftR shiftB) := rfl
@[simp] public theorem URAMStmt.shift_ifnz (shiftR shiftB r : ℕ) (s₁ s₂ : URAMStmt) :
    (URAMStmt.ifnz r s₁ s₂).shift shiftR shiftB =
      .ifnz (r + shiftR) (s₁.shift shiftR shiftB) (s₂.shift shiftR shiftB) := rfl
@[simp] public theorem URAMStmt.shift_whileNz (shiftR shiftB r : ℕ) (b : URAMStmt) :
    (URAMStmt.whileNz r b).shift shiftR shiftB =
      .whileNz (r + shiftR) (b.shift shiftR shiftB) := rfl

@[simp] public theorem encodeTuple_zero (t : Fin 0 → ℕ) : encodeTuple t = 0 := rfl
@[simp] public theorem encodeTuple_succ {k : ℕ} (t : Fin (k + 1) → ℕ) :
    encodeTuple t = cantorPair (t 0) (encodeTuple (fun i => t i.succ)) := rfl

public theorem encodePNatTuple_eq {k : ℕ} (t : Fin k → ℕ+) :
    encodePNatTuple t = encodeTuple (fun i => (t i).val) := rfl

public theorem progCantorPair_eq (dst r₁ r₂ t₁ t₂ : ℕ) :
    progCantorPair dst r₁ r₂ t₁ t₂ = URAMStmt.seqList [
      .instr (.nBin .add t₁ r₁ r₂),
      .instr (.nConst t₂ 1),
      .instr (.nBin .add t₂ t₁ t₂),
      .instr (.nBin .mul t₁ t₁ t₂),
      .instr (.nConst t₂ 2),
      .instr (.nBin .div t₁ t₁ t₂),
      .instr (.nBin .add dst t₁ r₂)
    ] := rfl

end

end Papers.arxiv_2310_04118
