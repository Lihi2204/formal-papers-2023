module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Hyland, Julian Gutierrez, Michael
   Wooldridge, "Incentive Engineering for Concurrent Games", arXiv:2307.05076,
   https://arxiv.org/abs/2307.05076, DOI: https://doi.org/10.4204/EPTCS.379.28. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05076.ATMToSynth
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared Bit-Counter, Bounded Configuration, and Run-Stepping Infrastructure for `2EXPTIME`-Hardness

Provides the reusable semantic machinery for proving exact equivalence of `atmToTwoPlayerGame`
with `MultiTapeATM.Accepts`:

* LSB-first binary counter and 1-bit ripple-carry arithmetic (`bitsToNat`, `carryAt`, `expBitAt`).
* Bounded ATM configurations `FinCfg k Q n m` faithfully representing all reachable configurations
  within space `S` inside the `2^m` tape window (`FinCfg.Matches`, `FinCfg.step`,
  `acceptsWithin_congr`).
* Clean state-decoding, one-step transition, proposition-satisfaction, cell-bit streaming, and
  Phase-2 post-mortem audit trace lemmas on runs of `atmToTwoPlayerGame`.

## Main definitions

* `Papers.arxiv_2307_05076.bitsToNat`, `carryAt`, `expBitAt`: LSB-first counter semantics.
* `Papers.arxiv_2307_05076.FinCfg`: finite bounded ATM configurations on `Fin (2^m)` cells.
* `Papers.arxiv_2307_05076.atmStateOf`: embedding of `(CoreState, ipos, bitIdx)` into arena
  states of `atmToTwoPlayerGame`.

## Main results

* `Papers.arxiv_2307_05076.bitsToNat_expBitAt`: ripple-carry addition invariant.
* `Papers.arxiv_2307_05076.FinCfg.step_matches`: bounded step preserves `FinCfg.Matches`.
* `Papers.arxiv_2307_05076.atmRun_cell_bits`: exact `m`-step bit-streaming semantics.
* `Papers.arxiv_2307_05076.atmRun_audit_phase`: exact Phase-2 post-mortem audit semantics.
-/

namespace Papers.arxiv_2307_05076

open Turing

public section

/-! ### LSB-First Binary Counter and 1-Bit Ripple-Carry Arithmetic -/

/-- Value of the lowest `j` LSB-first bits `bits 0, …, bits (j - 1)`. -/
@[expose] def bitsToNat (bits : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | j + 1 => bitsToNat bits j + (bits j).toNat * 2 ^ j

/-- Carry bit entering bit position `j` when adding `1` to `bits`. -/
@[expose] def carryAt (bits : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | j + 1 => carryAt bits j && bits j

/-- Expected bit `j` of `bits + 1`. -/
@[expose] def expBitAt (bits : ℕ → Bool) (j : ℕ) : Bool :=
  bits j ^^ carryAt bits j

/-- `allZero` flag after reading the first `j` bits. -/
@[expose] def allZeroAt (bits : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | j + 1 => allZeroAt bits j && !bits j

/-- `allOnes` flag after reading the first `j` bits. -/
@[expose] def allOnesAt (bits : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | j + 1 => allOnesAt bits j && bits j

/-- `isCenter` flag (checking equality with `2^(m - 1)`) after reading the first `j` bits. -/
@[expose] def isCenterAt (m : ℕ) (bits : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | j + 1 => isCenterAt m bits j && (bits j == (j == m - 1))

theorem bitsToNat_lt (bits : ℕ → Bool) (j : ℕ) : bitsToNat bits j < 2 ^ j := by
  induction j with
  | zero => simp [bitsToNat]
  | succ j ih =>
    simp only [bitsToNat, pow_succ']
    cases bits j <;> simp <;> omega

theorem bitsToNat_congr {b₁ b₂ : ℕ → Bool} {j : ℕ} (h : ∀ i < j, b₁ i = b₂ i) :
    bitsToNat b₁ j = bitsToNat b₂ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [bitsToNat, ih (fun i hi => h i (by omega)), h j (by omega)]

theorem bitsToNat_expBitAt (bits : ℕ → Bool) (j : ℕ) :
    bitsToNat (expBitAt bits) j + (carryAt bits j).toNat * 2 ^ j = bitsToNat bits j + 1 := by
  induction j with
  | zero => simp [bitsToNat, carryAt]
  | succ j ih =>
    simp only [bitsToNat, expBitAt, carryAt, pow_succ']
    cases hb : bits j <;> cases hc : carryAt bits j <;> simp [hc] at ih ⊢ <;> omega

theorem carryAt_eq_allOnesAt (bits : ℕ → Bool) (j : ℕ) :
    carryAt bits j = allOnesAt bits j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [carryAt, allOnesAt, ih]

theorem allOnesAt_eq_true_iff (bits : ℕ → Bool) (j : ℕ) :
    allOnesAt bits j = true ↔ ∀ i < j, bits i = true := by
  induction j with
  | zero => simp [allOnesAt]
  | succ j ih =>
    simp only [allOnesAt, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact h1 i hlt
      · exact h2
    · intro h
      exact ⟨fun i hi => h i (by omega), h j (by omega)⟩

theorem allZeroAt_eq_true_iff (bits : ℕ → Bool) (j : ℕ) :
    allZeroAt bits j = true ↔ ∀ i < j, bits i = false := by
  induction j with
  | zero => simp [allZeroAt]
  | succ j ih =>
    simp only [allZeroAt, Bool.and_eq_true, Bool.not_eq_true', ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact h1 i hlt
      · exact h2
    · intro h
      exact ⟨fun i hi => h i (by omega), h j (by omega)⟩

theorem isCenterAt_eq_true_iff (m : ℕ) (bits : ℕ → Bool) (j : ℕ) :
    isCenterAt m bits j = true ↔ ∀ i < j, bits i = (i == m - 1) := by
  induction j with
  | zero => simp [isCenterAt]
  | succ j ih =>
    simp only [isCenterAt, Bool.and_eq_true, beq_iff_eq, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact h1 i hlt
      · exact h2
    · intro h
      exact ⟨fun i hi => h i (by omega), h j (by omega)⟩

theorem bitsToNat_eq_zero_iff (bits : ℕ → Bool) (j : ℕ) :
    bitsToNat bits j = 0 ↔ allZeroAt bits j = true := by
  rw [allZeroAt_eq_true_iff]
  induction j with
  | zero => simp [bitsToNat]
  | succ j ih =>
    simp only [bitsToNat]
    have hpow : 0 < 2 ^ j := Nat.two_pow_pos j
    constructor
    · intro h i hi
      have h1 : bitsToNat bits j = 0 := by omega
      have h2 : (bits j).toNat = 0 := by
        cases hb : bits j <;> simp [hb] at h ⊢
      have hbf : bits j = false := by cases hb : bits j <;> simp [hb] at h2 ⊢
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact ih.mp h1 i hlt
      · exact hbf
    · intro h
      have h1 : bitsToNat bits j = 0 := ih.mpr (fun i hi => h i (by omega))
      rw [h1, h j (by omega)]
      simp

theorem bitsToNat_eq_allOnes_iff (bits : ℕ → Bool) (j : ℕ) :
    bitsToNat bits j = 2 ^ j - 1 ↔ allOnesAt bits j = true := by
  rw [allOnesAt_eq_true_iff]
  induction j with
  | zero => simp [bitsToNat]
  | succ j ih =>
    simp only [bitsToNat, pow_succ']
    have hlt := bitsToNat_lt bits j
    have hpow : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    constructor
    · intro h i hi
      have hbt : bits j = true := by
        cases hb : bits j
        · simp [hb] at h; omega
        · rfl
      have h1 : bitsToNat bits j = 2 ^ j - 1 := by simp [hbt] at h; omega
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt' | rfl
      · exact ih.mp h1 i hlt'
      · exact hbt
    · intro h
      have h1 : bitsToNat bits j = 2 ^ j - 1 := ih.mpr (fun i hi => h i (by omega))
      rw [h1, h j (by omega)]
      simp; omega

theorem bitsToNat_testBit (a j : ℕ) : bitsToNat a.testBit j = a % 2 ^ j := by
  induction j with
  | zero => simp [bitsToNat, Nat.mod_one]
  | succ j ih =>
    simp only [bitsToNat, ih, Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : a % 2 ^ (j + 1) = a % 2 ^ j + (a / 2 ^ j % 2) * 2 ^ j := by
      have h1 : a = a % 2 ^ j + (a / 2 ^ j) * 2 ^ j := by
        have := Nat.mod_add_div a (2 ^ j)
        rw [Nat.mul_comm (2 ^ j) (a / 2 ^ j)] at this
        omega
      have h2 : a / 2 ^ j = a / 2 ^ j % 2 + 2 * (a / 2 ^ j / 2) := by
        have := Nat.mod_add_div (a / 2 ^ j) 2; omega
      have hlt1 : a % 2 ^ j < 2 ^ j := Nat.mod_lt _ (Nat.two_pow_pos j)
      have hlt2 : a / 2 ^ j % 2 < 2 := Nat.mod_lt _ (by omega)
      have hlt : a % 2 ^ j + (a / 2 ^ j % 2) * 2 ^ j < 2 ^ (j + 1) := by
        rw [pow_succ']
        rcases (show a / 2 ^ j % 2 = 0 ∨ a / 2 ^ j % 2 = 1 by omega) with h0 | h0 <;>
          simp [h0] <;> omega
      conv_lhs => rw [h1, h2]
      have hrew : a % 2 ^ j + (a / 2 ^ j % 2 + 2 * (a / 2 ^ j / 2)) * 2 ^ j =
          (a % 2 ^ j + (a / 2 ^ j % 2) * 2 ^ j) + 2 ^ (j + 1) * (a / 2 ^ j / 2) := by
        rw [pow_succ']; ring
      rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    rw [hdiv]
    rcases (show a / 2 ^ j % 2 = 0 ∨ a / 2 ^ j % 2 = 1 by omega) with h0 | h0 <;>
      simp [h0]

theorem bitsToNat_testBit_of_lt {a j : ℕ} (ha : a < 2 ^ j) :
    bitsToNat a.testBit j = a := by
  rw [bitsToNat_testBit, Nat.mod_eq_of_lt ha]

theorem testBit_bitsToNat {bits : ℕ → Bool} {j i : ℕ} (hi : i < j) :
    (bitsToNat bits j).testBit i = bits i := by
  induction j with
  | zero => omega
  | succ j ih =>
    simp only [bitsToNat]
    have hlt := bitsToNat_lt bits j
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt' | rfl
    · rw [Nat.testBit_eq_decide_div_mod_eq]
      have hpow : ∃ d, 2 ^ j = 2 ^ i * (2 * d) := by
        refine ⟨2 ^ (j - i - 1), ?_⟩
        rw [← pow_succ', ← pow_add, show i + (j - i - 1 + 1) = j by omega]
      obtain ⟨d, hd⟩ := hpow
      have hdiv : (bitsToNat bits j + (bits j).toNat * 2 ^ j) / 2 ^ i =
          bitsToNat bits j / 2 ^ i + (bits j).toNat * (2 * d) := by
        rw [hd, ← Nat.mul_assoc, Nat.mul_comm ((bits j).toNat) (2 ^ i), Nat.mul_assoc,
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
      rw [hdiv, show (bits j).toNat * (2 * d) = 2 * ((bits j).toNat * d) by ring,
        Nat.add_mul_mod_self_left, ← Nat.testBit_eq_decide_div_mod_eq, ih hlt']
    · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.mul_comm (bits i).toNat (2 ^ i),
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos i), Nat.div_eq_of_lt hlt, Nat.zero_add]
      cases bits i <;> simp

theorem bitsToNat_eq_iff {b₁ b₂ : ℕ → Bool} {m : ℕ} :
    bitsToNat b₁ m = bitsToNat b₂ m ↔ ∀ j < m, b₁ j = b₂ j := by
  constructor
  · intro h j hj
    have h1 := testBit_bitsToNat (bits := b₁) hj
    have h2 := testBit_bitsToNat (bits := b₂) hj
    rw [← h1, ← h2, h]
  · exact bitsToNat_congr

theorem bitsToNat_eq_half_iff {m : ℕ} (hm : 1 ≤ m) (bits : ℕ → Bool) :
    bitsToNat bits m = 2 ^ (m - 1) ↔ isCenterAt m bits m = true := by
  rw [isCenterAt_eq_true_iff]
  have hhalf_lt : 2 ^ (m - 1) < 2 ^ m := Nat.pow_lt_pow_right (by norm_num) (by omega)
  rw [← bitsToNat_testBit_of_lt hhalf_lt, bitsToNat_eq_iff]
  constructor
  · intro h i hi
    rw [h i hi, Nat.testBit_two_pow]
    by_cases him : i = m - 1
    · subst him; simp
    · simp [him, Ne.symm him]
  · intro h i hi
    rw [h i hi, Nat.testBit_two_pow]
    by_cases him : i = m - 1
    · subst him; simp
    · simp [him, Ne.symm him]

theorem expBitAt_eq_succ_testBit {bits : ℕ → Bool} {m : ℕ} (hnot : allOnesAt bits m = false)
    {j : ℕ} (hj : j < m) :
    expBitAt bits j = (bitsToNat bits m + 1).testBit j := by
  have hcarry : carryAt bits m = false := by rw [carryAt_eq_allOnesAt, hnot]
  have hsum := bitsToNat_expBitAt bits m
  rw [hcarry] at hsum
  simp only [Bool.toNat_false, zero_mul, add_zero] at hsum
  rw [← hsum, testBit_bitsToNat hj]

/-! ### Bounded ATM Configurations (`FinCfg`) and Equivalence Modulo Output Tracker -/

theorem cfg_inputSymbol_eq {k : ℕ} {Q : Type} {w : List Bool} (c : Cfg k Bool Q w) :
    c.inputSymbol =
      if c.inputPos.val = 0 then none
      else if c.inputPos.val = w.length + 1 then none
      else some (w.getD (c.inputPos.val - 1) false) := by
  by_cases h0 : c.inputPos.val = 0
  · simp [h0, inputSymbol_eq_none_of_boundary (Or.inl h0)]
  · by_cases h1 : c.inputPos.val = w.length + 1
    · simp [h1, inputSymbol_eq_none_of_boundary (Or.inr h1)]
    · have hlt : c.inputPos.val - 1 < w.length := by have := c.inputPos.isLt; omega
      have hinner := inputSymbolInner (cfg := c) (c.inputPos.val - 1) (by omega) hlt
      simp [h0, h1, hinner, List.getD_eq_getElem?_getD, hlt]

/-- Two configurations with identical state, input head, work tapes, work heads, and `OutTrack`
projection agree on `AcceptsWithin rem`. -/
theorem acceptsWithin_congr {k : ℕ} {Q : Type} (atm : MultiTapeATM k Bool Q) {w : List Bool}
    {rem : ℕ} {c₁ c₂ : Cfg k Bool Q w}
    (hs : c₁.state = c₂.state) (hi : c₁.inputPos = c₂.inputPos)
    (hwt : c₁.workTapes = c₂.workTapes) (hwp : c₁.workTapePos = c₂.workTapePos)
    (hout : OutTrack.ofList c₁.output = OutTrack.ofList c₂.output) :
    atm.AcceptsWithin rem c₁ ↔ atm.AcceptsWithin rem c₂ := by
  induction rem generalizing c₁ c₂ with
  | zero =>
    simp only [MultiTapeATM.AcceptsWithin, hs, ← OutTrack.ofList_eq_oneTrue_iff, hout]
  | succ rem ih =>
    rcases hst : c₁.state with _ | q
    · have hst2 : c₂.state = none := hs ▸ hst
      rw [atm.acceptsWithin_of_halted hst, atm.acceptsWithin_of_halted hst2,
        ← OutTrack.ofList_eq_oneTrue_iff, ← OutTrack.ofList_eq_oneTrue_iff, hout]
    · have hst2 : c₂.state = some q := hs ▸ hst
      have hinSym : c₁.inputSymbol = c₂.inputSymbol := by
        rw [cfg_inputSymbol_eq, cfg_inputSymbol_eq, hi]
      have hws : c₁.workTapeSymbols = c₂.workTapeSymbols := by
        funext r; unfold Cfg.workTapeSymbols; rw [hwt, hwp]
      have hnext : ∀ b, atm.AcceptsWithin rem (atm.next b c₁) ↔
          atm.AcceptsWithin rem (atm.next b c₂) := by
        intro b
        rw [atm.next_of_state hst, atm.next_of_state hst2, hinSym, hws]
        refine ih rfl (by simp [Action.apply, hi]) ?_ (by funext r; simp [Action.apply, hwp]) ?_
        · funext r z
          rw [Action.apply_workTapes_eq_ite, Action.apply_workTapes_eq_ite, hwt, hwp]
        · simp only [Action.apply_output, OutTrack.ofList_append_option, hout]
      cases hu : atm.universal q
      · rw [atm.acceptsWithin_succ_of_existential hst hu,
          atm.acceptsWithin_succ_of_existential hst2 hu]
        exact exists_congr hnext
      · rw [atm.acceptsWithin_succ_of_universal hst hu,
          atm.acceptsWithin_succ_of_universal hst2 hu]
        exact forall_congr' hnext

/-- Finite representation of an ATM configuration within the `2^m`-cell work-tape window. -/
@[ext]
structure FinCfg (k : ℕ) (Q : Type) (n m : ℕ) : Type where
  /-- Current control state (`none` when halted). -/
  state : Option Q
  /-- Current input-tape head position in `{0, …, n + 1}`. -/
  inputPos : Fin (n + 2)
  /-- Three-state tracker recording whether output is `[]`, `[true]`, or ruined. -/
  out : OutTrack
  /-- Contents of the `k` work tapes inside the `2^m`-cell window. -/
  tape : Fin k → Fin (2 ^ m) → Option Bool
  /-- Head positions on the `k` work tapes inside the `2^m`-cell window. -/
  head : Fin k → Fin (2 ^ m)
  deriving DecidableEq

/-- Explicit equivalence witnessing `Fintype (FinCfg k Q n m)`. -/
def finCfgEquivProd (k : ℕ) (Q : Type) (n m : ℕ) :
    FinCfg k Q n m ≃
      Option Q × Fin (n + 2) × OutTrack × (Fin k → Fin (2 ^ m) → Option Bool) ×
        (Fin k → Fin (2 ^ m)) where
  toFun fc := (fc.state, fc.inputPos, fc.out, fc.tape, fc.head)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeFinCfg {k : ℕ} {Q : Type} [Fintype Q] {n m : ℕ} :
    Fintype (FinCfg k Q n m) := by
  have : Fintype (Fin k → Fin (2 ^ m) → Option Bool) := inferInstance
  have : Fintype (Fin k → Fin (2 ^ m)) := inferInstance
  exact Fintype.ofEquiv _ (finCfgEquivProd k Q n m).symm

instance instNonemptyFinCfg {k : ℕ} {Q : Type} {n m : ℕ} :
    Nonempty (FinCfg k Q n m) :=
  ⟨⟨none, ⟨0, by omega⟩, .empty, fun _ _ => none, fun _ => ⟨0, Nat.two_pow_pos m⟩⟩⟩

namespace FinCfg

/-- Coordinate conversion from `Fin (2 ^ m)` address to integer tape position
`z(a) = a - 2^(m - 1)`. -/
@[expose] def addrToInt (m : ℕ) (a : Fin (2 ^ m)) : ℤ :=
  (a.val : ℤ) - ((2 ^ (m - 1) : ℕ) : ℤ)

/-- `fc` faithfully represents concrete ATM configuration `c` inside the `2^m` window. -/
@[expose] def Matches {k : ℕ} {Q : Type} {w : List Bool} {m : ℕ}
    (fc : FinCfg k Q w.length m) (c : Cfg k Bool Q w) : Prop :=
  fc.state = c.state ∧
  fc.inputPos = c.inputPos ∧
  fc.out = OutTrack.ofList c.output ∧
  (∀ r, (fc.head r).val = (((2 ^ (m - 1) : ℕ) : ℤ) + c.workTapePos r).toNat ∧
    1 ≤ (fc.head r).val ∧ (fc.head r).val + 1 < 2 ^ m) ∧
  (∀ r (a : Fin (2 ^ m)), fc.tape r a = c.workTapes r (addrToInt m a))

/-- Initial bounded configuration matching `Cfg.init q₀ w`. -/
@[expose] def init {k : ℕ} {Q : Type} (q₀ : Q) (n m : ℕ) (hm : 4 ≤ m) : FinCfg k Q n m where
  state := some q₀
  inputPos := ⟨1, by omega⟩
  out := .empty
  tape := fun _ _ => none
  head := fun _ => ⟨2 ^ (m - 1), Nat.pow_lt_pow_right (by norm_num) (by omega)⟩

theorem init_state {k : ℕ} {Q : Type} (q₀ : Q) (n m : ℕ) (hm : 4 ≤ m) :
    (FinCfg.init (k := k) q₀ n m hm).state = some q₀ := rfl

theorem init_inputPos {k : ℕ} {Q : Type} (q₀ : Q) (n m : ℕ) (hm : 4 ≤ m) :
    (FinCfg.init (k := k) q₀ n m hm).inputPos = ⟨1, by omega⟩ := rfl

theorem init_out {k : ℕ} {Q : Type} (q₀ : Q) (n m : ℕ) (hm : 4 ≤ m) :
    (FinCfg.init (k := k) q₀ n m hm).out = .empty := rfl

theorem init_tape {k : ℕ} {Q : Type} (q₀ : Q) (n m : ℕ) (hm : 4 ≤ m) (r : Fin k)
    (a : Fin (2 ^ m)) : (FinCfg.init (k := k) q₀ n m hm).tape r a = none := rfl

theorem init_head {k : ℕ} {Q : Type} (q₀ : Q) (n m : ℕ) (hm : 4 ≤ m) (r : Fin k) :
    (FinCfg.init (k := k) q₀ n m hm).head r =
      ⟨2 ^ (m - 1), Nat.pow_lt_pow_right (by norm_num) (by omega)⟩ := rfl

theorem init_matches {k : ℕ} {Q : Type} (atm : MultiTapeATM k Bool Q) (w : List Bool)
    {m : ℕ} (hm : 4 ≤ m) :
    (FinCfg.init (k := k) atm.toPTM.toNTM.q₀ w.length m hm).Matches
      (atm.toPTM.toNTM.initCfg w) := by
  refine ⟨rfl, rfl, rfl, fun r => ?_, fun r a => rfl⟩
  have h1 : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
  have h2 : 2 ^ (m - 1) + 1 < 2 ^ m := by
    have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
      rw [← pow_succ', show m - 1 + 1 = m by omega]
    have hge2 : 2 ≤ 2 ^ (m - 1) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  refine ⟨by
    dsimp only [MultiTapeNTM.initCfg, Cfg.init, FinCfg.init]
    rw [add_zero, Int.toNat_natCast], h1, h2⟩

/-- Lift `fc : FinCfg k Q w.length m` back to a concrete `Cfg k Bool Q w` (blank outside the
`2^m` window). -/
@[expose] def toCfg {k : ℕ} {Q : Type} {w : List Bool} {m : ℕ}
    (fc : FinCfg k Q w.length m) : Cfg k Bool Q w where
  state := fc.state
  inputPos := fc.inputPos
  workTapes r z :=
    let off : ℤ := z + ((2 ^ (m - 1) : ℕ) : ℤ)
    if h : 0 ≤ off ∧ off.toNat < 2 ^ m then fc.tape r ⟨off.toNat, h.2⟩ else none
  workTapePos r := addrToInt m (fc.head r)
  output := match fc.out with
    | .empty => []
    | .oneTrue => [true]
    | .ruined => [false]

theorem toCfg_acceptsWithin_iff {k : ℕ} {Q : Type} (atm : MultiTapeATM k Bool Q)
    {w : List Bool} {m S rem : ℕ} (hm : 4 ≤ m) (hwin : S + 1 < 2 ^ (m - 1))
    (hS : atm.toPTM.toNTM.RunsInSpace w S) (coins : List Bool)
    {fc : FinCfg k Q w.length m}
    (hmatch : fc.Matches (atm.toPTM.stepCoins coins (atm.toPTM.toNTM.initCfg w))) :
    atm.AcceptsWithin rem fc.toCfg ↔
      atm.AcceptsWithin rem (atm.toPTM.stepCoins coins (atm.toPTM.toNTM.initCfg w)) := by
  set c := atm.toPTM.stepCoins coins (atm.toPTM.toNTM.initCfg w)
  obtain ⟨hst, hi, hout, hhead, htape⟩ := hmatch
  refine acceptsWithin_congr atm hst hi ?_ ?_ ?_
  · funext r z
    dsimp only [toCfg]
    split_ifs with h
    · rw [htape r ⟨(z + ((2 ^ (m - 1) : ℕ) : ℤ)).toNat, h.2⟩]
      unfold addrToInt
      congr 1
      dsimp only
      omega
    · have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
        rw [← pow_succ', show m - 1 + 1 = m by omega]
      have hgeS : S ≤ z.natAbs := by
        by_contra hlt
        push Not at hlt
        apply h
        refine ⟨by omega, ?_⟩
        omega
      exact (stepCoins_workTapes_eq_none atm hS coins r z hgeS).symm
  · funext r
    dsimp only [toCfg, addrToInt]
    have hpos : (c.workTapePos r).natAbs < S := stepCoins_workTapePos_natAbs_lt atm hS coins r
    have hh := (hhead r).1
    omega
  · dsimp only [toCfg]
    rw [← hout]
    cases fc.out <;> rfl

theorem toCfg_next_acceptsWithin_iff {k : ℕ} {Q : Type} (atm : MultiTapeATM k Bool Q)
    {w : List Bool} {m S rem : ℕ} (hm : 4 ≤ m) (hwin : S + 1 < 2 ^ (m - 1))
    (hS : atm.toPTM.toNTM.RunsInSpace w S) (coins : List Bool)
    {fc : FinCfg k Q w.length m}
    (hmatch : fc.Matches (atm.toPTM.stepCoins coins (atm.toPTM.toNTM.initCfg w)))
    (b : Bool) :
    atm.AcceptsWithin rem (atm.next b fc.toCfg) ↔
      atm.AcceptsWithin rem
        (atm.next b (atm.toPTM.stepCoins coins (atm.toPTM.toNTM.initCfg w))) := by
  set c := atm.toPTM.stepCoins coins (atm.toPTM.toNTM.initCfg w)
  obtain ⟨hst, hi, hout, hhead, htape⟩ := hmatch
  have hwtEq : fc.toCfg.workTapes = c.workTapes := by
    funext r z
    dsimp only [toCfg]
    split_ifs with h
    · rw [htape r ⟨(z + ((2 ^ (m - 1) : ℕ) : ℤ)).toNat, h.2⟩]
      unfold addrToInt; congr 1; dsimp only; omega
    · have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ', show m - 1 + 1 = m by omega]
      have hgeS : S ≤ z.natAbs := by
        by_contra hlt; push Not at hlt; apply h; refine ⟨by omega, by omega⟩
      exact (stepCoins_workTapes_eq_none atm hS coins r z hgeS).symm
  have hwpEq : fc.toCfg.workTapePos = c.workTapePos := by
    funext r
    dsimp only [toCfg, addrToInt]
    have hpos : (c.workTapePos r).natAbs < S := stepCoins_workTapePos_natAbs_lt atm hS coins r
    have hh := (hhead r).1
    omega
  have houtEq : OutTrack.ofList fc.toCfg.output = OutTrack.ofList c.output := by
    dsimp only [toCfg]; rw [← hout]; cases fc.out <;> rfl
  rcases hq : c.state with _ | q
  · have hfq : fc.toCfg.state = none := hst.trans hq
    rw [atm.next_of_halted hfq, atm.next_of_halted hq]
    exact acceptsWithin_congr atm (hfq.trans hq.symm) hi hwtEq hwpEq houtEq
  · have hfq : fc.toCfg.state = some q := hst.trans hq
    have hi' : fc.toCfg.inputPos = c.inputPos := hi
    have hinSym : fc.toCfg.inputSymbol = c.inputSymbol := by
      rw [cfg_inputSymbol_eq, cfg_inputSymbol_eq, hi']
    have hws : fc.toCfg.workTapeSymbols = c.workTapeSymbols := by
      funext r; unfold Cfg.workTapeSymbols; rw [hwtEq, hwpEq]
    rw [atm.next_of_state hfq, atm.next_of_state hq, hinSym, hws]
    refine acceptsWithin_congr atm rfl (by simp [Action.apply, hi']) ?_
      (by funext r; simp [Action.apply, hwpEq]) ?_
    · funext r z
      rw [Action.apply_workTapes_eq_ite, Action.apply_workTapes_eq_ite, hwtEq, hwpEq]
    · simp only [Action.apply_output, OutTrack.ofList_append_option, houtEq]

/-- One-step transition of `FinCfg` under ATM move `b`. -/
@[expose] def step {k : ℕ} {Q : Type} (atm : MultiTapeATM k Bool Q) (w : List Bool) {m : ℕ}
    (fc : FinCfg k Q w.length m) (b : Bool) : FinCfg k Q w.length m :=
  match fc.state with
  | none => fc
  | some q =>
    let inSym : Option Bool :=
      if fc.inputPos.val = 0 then none
      else if fc.inputPos.val = w.length + 1 then none
      else some (w.getD (fc.inputPos.val - 1) false)
    let hs : Fin k → Option Bool := fun r => fc.tape r (fc.head r)
    let act := atm.action q inSym hs b
    { state := act.state
      inputPos := moveInputPos fc.inputPos act.inputTape
      out := fc.out.push act.output
      tape := fun r a =>
        if a = fc.head r then (act.workTapes r).1.getD (fc.tape r a) else fc.tape r a
      head := fun r =>
        match (act.workTapes r).2 with
        | .neg => ⟨if (fc.head r).val = 0 then 0 else (fc.head r).val - 1, by
            split_ifs <;> have := (fc.head r).isLt <;> omega⟩
        | .zero => fc.head r
        | .pos => ⟨if (fc.head r).val + 1 < 2 ^ m then (fc.head r).val + 1 else 2 ^ m - 1, by
            split_ifs <;> have := Nat.two_pow_pos m <;> omega⟩ }

theorem step_state_of_some {k : ℕ} {Q : Type} (atm : MultiTapeATM k Bool Q) (w : List Bool)
    {m : ℕ} (fc : FinCfg k Q w.length m) (b : Bool) {q : Q} (hq : fc.state = some q) :
    let inSym : Option Bool :=
      if fc.inputPos.val = 0 then none
      else if fc.inputPos.val = w.length + 1 then none
      else some (w.getD (fc.inputPos.val - 1) false)
    (fc.step atm w b).state = (atm.action q inSym (fun r => fc.tape r (fc.head r)) b).state := by
  unfold step; rw [hq]

theorem step_inputPos_of_some {k : ℕ} {Q : Type} (atm : MultiTapeATM k Bool Q) (w : List Bool)
    {m : ℕ} (fc : FinCfg k Q w.length m) (b : Bool) {q : Q} (hq : fc.state = some q) :
    let inSym : Option Bool :=
      if fc.inputPos.val = 0 then none
      else if fc.inputPos.val = w.length + 1 then none
      else some (w.getD (fc.inputPos.val - 1) false)
    (fc.step atm w b).inputPos =
      moveInputPos fc.inputPos
        (atm.action q inSym (fun r => fc.tape r (fc.head r)) b).inputTape := by
  unfold step; rw [hq]

theorem step_out_of_some {k : ℕ} {Q : Type} (atm : MultiTapeATM k Bool Q) (w : List Bool)
    {m : ℕ} (fc : FinCfg k Q w.length m) (b : Bool) {q : Q} (hq : fc.state = some q) :
    let inSym : Option Bool :=
      if fc.inputPos.val = 0 then none
      else if fc.inputPos.val = w.length + 1 then none
      else some (w.getD (fc.inputPos.val - 1) false)
    (fc.step atm w b).out =
      fc.out.push (atm.action q inSym (fun r => fc.tape r (fc.head r)) b).output := by
  unfold step; rw [hq]

theorem step_tape_of_some {k : ℕ} {Q : Type} (atm : MultiTapeATM k Bool Q) (w : List Bool)
    {m : ℕ} (fc : FinCfg k Q w.length m) (b : Bool) {q : Q} (hq : fc.state = some q)
    (r : Fin k) (a : Fin (2 ^ m)) :
    let inSym : Option Bool :=
      if fc.inputPos.val = 0 then none
      else if fc.inputPos.val = w.length + 1 then none
      else some (w.getD (fc.inputPos.val - 1) false)
    let act := atm.action q inSym (fun r' => fc.tape r' (fc.head r')) b
    (fc.step atm w b).tape r a =
      if a = fc.head r then (act.workTapes r).1.getD (fc.tape r a) else fc.tape r a := by
  unfold step; rw [hq]

theorem step_head_of_some {k : ℕ} {Q : Type} (atm : MultiTapeATM k Bool Q) (w : List Bool)
    {m : ℕ} (fc : FinCfg k Q w.length m) (b : Bool) {q : Q} (hq : fc.state = some q)
    (r : Fin k) :
    let inSym : Option Bool :=
      if fc.inputPos.val = 0 then none
      else if fc.inputPos.val = w.length + 1 then none
      else some (w.getD (fc.inputPos.val - 1) false)
    let act := atm.action q inSym (fun r' => fc.tape r' (fc.head r')) b
    (fc.step atm w b).head r =
      match (act.workTapes r).2 with
      | .neg => ⟨if (fc.head r).val = 0 then 0 else (fc.head r).val - 1, by
          split_ifs <;> have := (fc.head r).isLt <;> omega⟩
      | .zero => fc.head r
      | .pos => ⟨if (fc.head r).val + 1 < 2 ^ m then (fc.head r).val + 1 else 2 ^ m - 1, by
          split_ifs <;> have := Nat.two_pow_pos m <;> omega⟩ := by
  unfold step; rw [hq]

theorem step_matches {k : ℕ} {Q : Type} (atm : MultiTapeATM k Bool Q)
    {w : List Bool} {m S : ℕ} (hm : 4 ≤ m) (hwin : S + 1 < 2 ^ (m - 1))
    (hS : atm.toPTM.toNTM.RunsInSpace w S) (coins : List Bool)
    {fc : FinCfg k Q w.length m}
    (hmatch : fc.Matches (atm.toPTM.stepCoins coins (atm.toPTM.toNTM.initCfg w)))
    (b : Bool) :
    (fc.step atm w b).Matches
      (atm.next b (atm.toPTM.stepCoins coins (atm.toPTM.toNTM.initCfg w))) := by
  set c := atm.toPTM.stepCoins coins (atm.toPTM.toNTM.initCfg w)
  have hc' : atm.next b c = atm.toPTM.stepCoins (coins ++ [b]) (atm.toPTM.toNTM.initCfg w) := by
    rw [MultiTapePTM.stepCoins_append, MultiTapePTM.stepCoins_cons, MultiTapePTM.stepCoins_nil]
    rfl
  obtain ⟨hst, hi, hout, hhead, htape⟩ := hmatch
  rcases hq : c.state with _ | q
  · have hfq : fc.state = none := hst.trans hq
    rw [atm.next_of_halted hq]
    unfold FinCfg.step
    rw [hfq]
    exact ⟨hst, hi, hout, hhead, htape⟩
  · have hfq : fc.state = some q := hst.trans hq
    rw [atm.next_of_state hq]
    have hin : (if fc.inputPos.val = 0 then none
        else if fc.inputPos.val = w.length + 1 then none
        else some (w.getD (fc.inputPos.val - 1) false)) = c.inputSymbol := by
      rw [hi, cfg_inputSymbol_eq]
    have hws : (fun r => fc.tape r (fc.head r)) = c.workTapeSymbols := by
      funext r
      rw [htape r (fc.head r)]
      unfold Cfg.workTapeSymbols addrToInt
      have hpos : (c.workTapePos r).natAbs < S := stepCoins_workTapePos_natAbs_lt atm hS coins r
      have hh := (hhead r).1
      congr 1; omega
    unfold FinCfg.step
    rw [hfq]
    dsimp only
    rw [hin, hws]
    set act := atm.action q c.inputSymbol c.workTapeSymbols b
    refine ⟨rfl, by simp [Action.apply, hi],
      by simp [Action.apply, OutTrack.ofList_append_option, hout],
      fun r => ?_, fun r a => ?_⟩
    · have hpos : (c.workTapePos r).natAbs < S := stepCoins_workTapePos_natAbs_lt atm hS coins r
      have hpos' : ((act.apply c).workTapePos r).natAbs < S := by
        have := stepCoins_workTapePos_natAbs_lt atm hS (coins ++ [b]) r
        rwa [← hc', atm.next_of_state hq] at this
      have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
        rw [← pow_succ', show m - 1 + 1 = m by omega]
      have hh := hhead r
      have hmove : (act.apply c).workTapePos r = c.workTapePos r + (act.workTapes r).2 := rfl
      cases hd : (act.workTapes r).2 with
      | zero =>
        simp only [hd] at hmove hpos' ⊢
        change (act.apply c).workTapePos r = c.workTapePos r + (0 : ℤ) at hmove
        exact ⟨by omega, hh.2.1, hh.2.2⟩
      | neg =>
        simp only [hd] at hmove hpos' ⊢
        change (act.apply c).workTapePos r = c.workTapePos r + (-1 : ℤ) at hmove
        refine ⟨by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega⟩
      | pos =>
        simp only [hd] at hmove hpos' ⊢
        change (act.apply c).workTapePos r = c.workTapePos r + (1 : ℤ) at hmove
        refine ⟨by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega⟩
    · rw [Action.apply_workTapes_eq_ite]
      dsimp only
      have hpos : (c.workTapePos r).natAbs < S := stepCoins_workTapePos_natAbs_lt atm hS coins r
      have hh := (hhead r).1
      have hiff : a = fc.head r ↔ addrToInt m a = c.workTapePos r := by
        constructor
        · intro ha; subst ha; unfold addrToInt; omega
        · intro hz; apply Fin.ext; unfold addrToInt at hz; omega
      by_cases ha : a = fc.head r
      · have h1 := hiff.mp ha
        subst ha
        simp [h1, htape r (fc.head r)]
      · simp [ha, mt hiff.mpr ha, htape r a]

end FinCfg

/-! ### Game-Run Stepping, Label Decoding, Cell-Bit Streaming, and Audit Phase -/

/-- Lift `(c, ipos, bitIdx)` into a state `Fin (G.statesMinusOne + 1)` of `atmToTwoPlayerGame`. -/
def atmStateOf {k : ℕ} {Q : Type} [Fintype Q]
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ : ℕ) (w : List Bool)
    (c : CoreState k Q) (ipos : Fin (w.length + 2))
    (bitIdx : Fin (atmAddrBits deg c₁ c₂ w.length + 2)) :
    Fin ((atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).statesMinusOne + 1) :=
  ⟨atmStateIdx atm eCore deg c₁ c₂ w c ipos bitIdx,
    (atmToTwoPlayerGame_dims atm eCore eAct1 deg c₁ c₂ w).1.symm ▸
      atmStateIdx_lt atm eCore deg c₁ c₂ w c ipos bitIdx⟩

theorem atmStateOf_injective {k : ℕ} {Q : Type} [Fintype Q]
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ : ℕ) (w : List Bool)
    {c₁' c₂' : CoreState k Q} {i₁ i₂ : Fin (w.length + 2)}
    {b₁ b₂ : Fin (atmAddrBits deg c₁ c₂ w.length + 2)}
    (h : atmStateOf atm eCore eAct1 deg c₁ c₂ w c₁' i₁ b₁ =
      atmStateOf atm eCore eAct1 deg c₁ c₂ w c₂' i₂ b₂) :
    c₁' = c₂' ∧ i₁ = i₂ ∧ b₁ = b₂ :=
  atmStateIdx_injective atm eCore deg c₁ c₂ w (congrArg Fin.val h)

theorem atmStateOf_s0 {k : ℕ} {Q : Type} [Fintype Q]
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ : ℕ) (w : List Bool) :
    (atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).toArenaStructure.s₀ =
      atmStateOf atm eCore eAct1 deg c₁ c₂ w
        (.chooseHeads atm.toPTM.toNTM.q₀ .empty true) ⟨1, by omega⟩ ⟨0, by omega⟩ := by
  apply Fin.ext
  exact (atmStateIdx_init atm eCore deg c₁ c₂ w).symm

/-- Decode System's action from a 2-player action profile of `atmToTwoPlayerGame`. -/
def decodeSysAct {k : ℕ} {Q : Type} [Fintype Q]
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ : ℕ) (w : List Bool)
    (α : (atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).toArenaStructure.ActionProfile) :
    SysAct k :=
  let h := (atmToTwoPlayerGame_dims atm eCore eAct1 deg c₁ c₂ w).2.2.1
  let a0 : Fin ((atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).ac1MinusOne + 1) :=
    cast (by simp) (α 0)
  eAct1.symm ⟨a0.val, h ▸ a0.isLt⟩

/-- Decode Environment's Boolean action from a 2-player action profile of `atmToTwoPlayerGame`. -/
def decodeEnvAct {k : ℕ} {Q : Type} [Fintype Q]
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ : ℕ) (w : List Bool)
    (α : (atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).toArenaStructure.ActionProfile) :
    Bool :=
  let a1 : Fin ((atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).ac2MinusOne + 1) :=
    cast (by simp) (α 1)
  a1.val != 0

/-- Encode a `SysAct k` into System's action type in `atmToTwoPlayerGame`. -/
def encodeSysAct {k : ℕ} {Q : Type} [Fintype Q]
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ : ℕ) (w : List Bool) (a0 : SysAct k) :
    (atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).toArenaStructure.Ac 0 :=
  let h := (atmToTwoPlayerGame_dims atm eCore eAct1 deg c₁ c₂ w).2.2.1
  cast (by simp) (⟨(eAct1 a0).val, h.symm ▸ (eAct1 a0).isLt⟩ :
    Fin ((atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).ac1MinusOne + 1))

/-- Encode a `Bool` into Environment's action type in `atmToTwoPlayerGame`. -/
def encodeEnvAct {k : ℕ} {Q : Type} [Fintype Q]
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ : ℕ) (w : List Bool) (a1 : Bool) :
    (atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).toArenaStructure.Ac 1 :=
  let h := (atmToTwoPlayerGame_dims atm eCore eAct1 deg c₁ c₂ w).2.2.2.1
  cast (by simp) (⟨a1.toNat, h.symm ▸ by cases a1 <;> decide⟩ :
    Fin ((atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).ac2MinusOne + 1))

theorem decodeSysAct_encodeSysAct {k : ℕ} {Q : Type} [Fintype Q]
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ : ℕ) (w : List Bool)
    (α : (atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).toArenaStructure.ActionProfile)
    (a0 : SysAct k) (h : α 0 = encodeSysAct atm eCore eAct1 deg c₁ c₂ w a0) :
    decodeSysAct atm eCore eAct1 deg c₁ c₂ w α = a0 := by
  simp only [decodeSysAct, h, encodeSysAct, cast_cast, cast_eq, Fin.eta, Equiv.symm_apply_apply]

theorem decodeEnvAct_encodeEnvAct {k : ℕ} {Q : Type} [Fintype Q]
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ : ℕ) (w : List Bool)
    (α : (atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).toArenaStructure.ActionProfile)
    (a1 : Bool) (h : α 1 = encodeEnvAct atm eCore eAct1 deg c₁ c₂ w a1) :
    decodeEnvAct atm eCore eAct1 deg c₁ c₂ w α = a1 := by
  simp only [decodeEnvAct, h, encodeEnvAct, cast_cast, cast_eq]
  cases a1 <;> decide

theorem moveInputPos_eq_code {n : ℕ} (ipos : Fin (n + 2)) (m : SignType) :
    moveInputPos ipos m =
      if signTypeCode m == 0 then
        ⟨if ipos.val == 0 then 0 else ipos.val - 1, by split_ifs <;> have := ipos.isLt <;> omega⟩
      else if signTypeCode m == 2 then
        ⟨if ipos.val == n + 1 then n + 1 else ipos.val + 1, by
          split_ifs with h <;> have := ipos.isLt <;> simp only [beq_iff_eq] at h <;> omega⟩
      else ipos := by
  cases m with
  | zero => rw [signTypeCode_zero]; simp [moveInputPos]
  | neg =>
    simp only [signTypeCode_neg, beq_self_eq_true, ↓reduceIte]
    by_cases h0 : ipos.val = 0
    · have h0' : ipos = 0 := Fin.ext h0
      subst h0'
      apply Fin.ext
      simp [moveInputPos]
    · have h0' : ipos ≠ 0 := fun h => h0 (congrArg Fin.val h)
      rw [moveInputPos_neg_of_ne_left ipos h0']
      apply Fin.ext; simp [h0]
  | pos =>
    simp only [signTypeCode_pos, show ¬ ((2 : ℕ) == 0) = true by decide, beq_self_eq_true,
      ↓reduceIte]
    by_cases h1 : ipos.val = n + 1
    · have h1' : ipos = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := Fin.ext h1
      rw [h1']
      apply Fin.ext
      simp [moveInputPos_rightBoundary]
    · rw [moveInputPos_pos_of_ne_right ipos h1]
      apply Fin.ext; simp [h1]

/-- Exact one-step transition equation for `atmToTwoPlayerGame.toArenaStructure.trans`. -/
theorem atmArena_trans_eq {k : ℕ} {Q : Type} [Fintype Q]
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ : ℕ) (w : List Bool)
    (c : CoreState k Q) (ipos : Fin (w.length + 2))
    (bitIdx : Fin (atmAddrBits deg c₁ c₂ w.length + 2))
    (α : (atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).toArenaStructure.ActionProfile) :
    let G := atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w
    let m := atmAddrBits deg c₁ c₂ w.length
    let a0 := decodeSysAct atm eCore eAct1 deg c₁ c₂ w α
    let a1 := decodeEnvAct atm eCore eAct1 deg c₁ c₂ w α
    let inSym : Option Bool :=
      if ipos.val = 0 then none
      else if ipos.val = w.length + 1 then none
      else some (w.getD (ipos.val - 1) false)
    let res := coreStep atm c a0 a1 inSym (bitIdx.val == m - 1) (bitIdx.val == m)
    let nextIpos : Fin (w.length + 2) :=
      if res.2.1 == 0 then
        ⟨if ipos.val == 0 then 0 else ipos.val - 1, by split_ifs <;> have := ipos.isLt <;> omega⟩
      else if res.2.1 == 2 then
        ⟨if ipos.val == w.length + 1 then w.length + 1 else ipos.val + 1, by
          split_ifs with h <;> have := ipos.isLt <;> simp only [beq_iff_eq] at h <;> omega⟩
      else ipos
    let nextBit : Fin (m + 2) :=
      if res.2.2 == 0 then ⟨0, by omega⟩
      else ⟨if bitIdx.val + 1 < m + 2 then bitIdx.val + 1 else m + 1, by split_ifs <;> omega⟩
    G.toArenaStructure.trans (atmStateOf atm eCore eAct1 deg c₁ c₂ w c ipos bitIdx) α =
      atmStateOf atm eCore eAct1 deg c₁ c₂ w res.1 nextIpos nextBit := by
  dsimp only
  apply Fin.ext
  have hdims := atmToTwoPlayerGame_dims atm eCore eAct1 deg c₁ c₂ w
  let G := atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w
  let a0 := decodeSysAct atm eCore eAct1 deg c₁ c₂ w α
  let a1 := decodeEnvAct atm eCore eAct1 deg c₁ c₂ w α
  have h0 : (cast (by simp) (α 0) :
      Fin ((atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).ac1MinusOne + 1)).val =
      (eAct1 a0).val := by
    dsimp only [a0, decodeSysAct]
    simp
  set x1 : Fin ((atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).ac2MinusOne + 1) :=
    cast (by simp) (α 1)
  have h1 : x1.val = a1.toNat := by
    have hdef : a1 = (x1.val != 0) := rfl
    have hlt : x1.val < 2 := lt_of_lt_of_eq x1.isLt hdims.2.2.2.1
    rw [hdef]
    rcases (show x1.val = 0 ∨ x1.val = 1 by omega) with hv | hv <;> simp [hv]
  change G.transRaw (atmStateIdx atm eCore deg c₁ c₂ w c ipos bitIdx)
      ((cast (by simp) (α 0) :
          Fin ((atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).ac1MinusOne + 1)).val +
        (G.ac1MinusOne + 1) * x1.val) = _
  rw [h0, h1, hdims.2.2.1]
  exact atmToTwoPlayerGame_trans_eq atm eCore eAct1 deg c₁ c₂ w c ipos bitIdx a0 a1

/-- Trace satisfaction of atomic proposition `p < 5 + 9 * k + m` on the interpreted trace of `G`. -/
theorem atmRun_sat_var_iff {k : ℕ} {Q : Type} [Fintype Q]
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ : ℕ) (w : List Bool)
    (ρ : Run (atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).toArenaStructure)
    (t : ℕ) (c : CoreState k Q) (ipos : Fin (w.length + 2))
    (bitIdx : Fin (atmAddrBits deg c₁ c₂ w.length + 2))
    (hs : ρ.states t = atmStateOf atm eCore eAct1 deg c₁ c₂ w c ipos bitIdx)
    (p : ℕ) (hp : p < 5 + 9 * k + atmAddrBits deg c₁ c₂ w.length) :
    let G := atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w
    let m := atmAddrBits deg c₁ c₂ w.length
    let tr : ℕ → Set ℕ := fun τ =>
      (fun q : ℕ => (⟨q % (G.propsMinusOne + 1), Nat.mod_lt q (Nat.succ_pos _)⟩ :
        Fin (G.propsMinusOne + 1))) ⁻¹' ρ.trace τ
    LTL.Sat tr t (.var p) ↔
      (if hp0 : p < 5 + 9 * k then
        coreLabelBase c (bitIdx.val == 0)
          (decide (1 ≤ bitIdx.val) && decide (bitIdx.val ≤ m))
          (bitIdx.val == m) ⟨p, hp0⟩
      else
        coreIsAuditTrue c && (decide (1 ≤ bitIdx.val) && decide (bitIdx.val ≤ m)) &&
          (p == 5 + 9 * k + (bitIdx.val - 1))) = true := by
  dsimp only
  have hdims := atmToTwoPlayerGame_dims atm eCore eAct1 deg c₁ c₂ w
  simp only [LTL.sat_var, Set.mem_preimage, Run.trace_apply]
  change (atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).labelRaw (ρ.states t).val
      (p % ((atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).propsMinusOne + 1)) = true ↔ _
  rw [hs, hdims.2.1, Nat.mod_eq_of_lt hp]
  change (atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).labelRaw
      (atmStateIdx atm eCore deg c₁ c₂ w c ipos bitIdx) p = true ↔ _
  rw [atmToTwoPlayerGame_label_eq atm eCore eAct1 deg c₁ c₂ w c ipos bitIdx p hp]

/-- Exact `m`-step cell-bit streaming lemma: starting at `τ` in `cellBit` (`bitIdx = 0`) with
initial flags `(carry=true, allZero=true, allOnes=true, isCenter=true)` and streaming bits
`bits j := (decodeSysAct (ρ.actions (τ + j))).1`, for every `j ≤ m` the state at `τ + j` has
`bitIdx = j` and flags `(carryAt bits j, allZeroAt bits j, allOnesAt bits j, isCenterAt m bits j)`.
-/
theorem atmRun_cell_bits {k : ℕ} {Q : Type} [Fintype Q]
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ : ℕ) (w : List Bool)
    (ρ : Run (atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).toArenaStructure)
    (τ : ℕ) (q' : Option Q) (out' : OutTrack) (isInit : Bool)
    (hs : Fin k → Option Bool) (wAct : Fin k → Option (Option Bool) × SignType)
    (seenHead prevHead : Fin k → Bool) (firstCell : Bool)
    (ipos : Fin (w.length + 2))
    (hstart : ρ.states τ = atmStateOf atm eCore eAct1 deg c₁ c₂ w
      (.cellBit q' out' isInit hs wAct seenHead prevHead firstCell
        true true true true false false)
      ipos ⟨0, by omega⟩) :
    let m := atmAddrBits deg c₁ c₂ w.length
    let bits : ℕ → Bool := fun j =>
      (decodeSysAct atm eCore eAct1 deg c₁ c₂ w (ρ.actions (τ + j))).1
    ∀ j (hj : j ≤ m),
      ρ.states (τ + j) = atmStateOf atm eCore eAct1 deg c₁ c₂ w
        (.cellBit q' out' isInit hs wAct seenHead prevHead firstCell
          (carryAt bits j) (allZeroAt bits j) (allOnesAt bits j) (isCenterAt m bits j)
          (if j = 0 then false else bits (j - 1))
          (if j = 0 then false else expBitAt bits (j - 1)))
        ipos ⟨j, by omega⟩ := by
  dsimp only
  set bits : ℕ → Bool := fun j =>
    (decodeSysAct atm eCore eAct1 deg c₁ c₂ w (ρ.actions (τ + j))).1
  intro j hj
  induction j with
  | zero => exact hstart
  | succ j ih =>
    have hjlt : j < atmAddrBits deg c₁ c₂ w.length := by omega
    have hprev := ih (by omega)
    rw [show τ + (j + 1) = (τ + j) + 1 by omega, ρ.state_succ, hprev, atmArena_trans_eq]
    have hneM : (j == atmAddrBits deg c₁ c₂ w.length) = false := beq_false_of_ne (by omega)
    dsimp only
    rw [coreStep_cellBit]
    simp only [hneM, Bool.not_false, ↓reduceIte, beq_iff_eq, show ¬ ((1 : ℕ) = 0) by omega,
      show ¬ ((1 : ℕ) = 2) by omega, show j + 1 < atmAddrBits deg c₁ c₂ w.length + 2 by omega]
    rfl

/-- Exact Phase-2 post-mortem audit trace lemma: entering `(.audit false, ipos, 0)` at `τ_audit`
streams Environment's `m` bits `e j := decodeEnvAct (ρ.actions (τ_audit + j))` for `j < m` into
`audit_bit j` at step `τ_audit + j + 1`, then stays in `.accepted` forever from `τ_audit + m + 1`.
-/
theorem atmRun_audit_phase {k : ℕ} {Q : Type} [Fintype Q]
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ : ℕ) (w : List Bool)
    (ρ : Run (atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).toArenaStructure)
    (τ_audit : ℕ) (ipos : Fin (w.length + 2))
    (haud : ρ.states τ_audit = atmStateOf atm eCore eAct1 deg c₁ c₂ w (.audit false) ipos
      ⟨0, by omega⟩) :
    let m := atmAddrBits deg c₁ c₂ w.length
    let e : ℕ → Bool := fun j =>
      decodeEnvAct atm eCore eAct1 deg c₁ c₂ w (ρ.actions (τ_audit + j))
    (∀ j (hj : j ≤ m),
      ρ.states (τ_audit + j) = atmStateOf atm eCore eAct1 deg c₁ c₂ w
        (.audit (if j = 0 then false else e (j - 1))) ipos ⟨j, by omega⟩) ∧
    (∀ d, ρ.states (τ_audit + m + 1 + d) =
      atmStateOf atm eCore eAct1 deg c₁ c₂ w .accepted ipos ⟨0, by omega⟩) := by
  dsimp only
  set e : ℕ → Bool := fun j =>
    decodeEnvAct atm eCore eAct1 deg c₁ c₂ w (ρ.actions (τ_audit + j))
  have h1 : ∀ j (hj : j ≤ atmAddrBits deg c₁ c₂ w.length),
      ρ.states (τ_audit + j) = atmStateOf atm eCore eAct1 deg c₁ c₂ w
        (.audit (if j = 0 then false else e (j - 1))) ipos ⟨j, by omega⟩ := by
    intro j hj
    induction j with
    | zero => exact haud
    | succ j ih =>
      have hjlt : j < atmAddrBits deg c₁ c₂ w.length := by omega
      have hprev := ih (by omega)
      rw [show τ_audit + (j + 1) = (τ_audit + j) + 1 by omega, ρ.state_succ, hprev,
        atmArena_trans_eq]
      have hneM : (j == atmAddrBits deg c₁ c₂ w.length) = false := beq_false_of_ne (by omega)
      dsimp only
      rw [coreStep_audit]
      simp only [hneM, Bool.not_false, ↓reduceIte, beq_iff_eq, show ¬ ((1 : ℕ) = 0) by omega,
        show ¬ ((1 : ℕ) = 2) by omega, show j + 1 < atmAddrBits deg c₁ c₂ w.length + 2 by omega]
      rfl
  refine ⟨h1, ?_⟩
  intro d
  induction d with
  | zero =>
    rw [show τ_audit + atmAddrBits deg c₁ c₂ w.length + 1 + 0 =
        (τ_audit + atmAddrBits deg c₁ c₂ w.length) + 1 by omega,
      ρ.state_succ, h1 (atmAddrBits deg c₁ c₂ w.length) le_rfl, atmArena_trans_eq]
    dsimp only
    rw [coreStep_audit]
    simp only [beq_self_eq_true, Bool.not_true, beq_iff_eq]
    rfl
  | succ d ih =>
    rw [show τ_audit + atmAddrBits deg c₁ c₂ w.length + 1 + (d + 1) =
        (τ_audit + atmAddrBits deg c₁ c₂ w.length + 1 + d) + 1 by omega,
      ρ.state_succ, ih, atmArena_trans_eq]
    dsimp only
    rw [coreStep_accepted]
    simp only [beq_iff_eq, show ¬ ((1 : ℕ) = 0) by omega, show ¬ ((1 : ℕ) = 2) by omega,
      ↓reduceIte]

end

end Papers.arxiv_2307_05076
