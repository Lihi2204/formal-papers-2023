module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksei Udovenko, "DenseQMC: an efficient
   bit-slice implementation of the Quine-McCluskey algorithm", arXiv:2302.10083,
   https://arxiv.org/abs/2302.10083. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.WordRAM.BoundedExec
public import CslibFrontier.Computability.WordRAM.ListOutput
public import Papers.arxiv_2302_10083.InputExpansion
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Word-RAM DenseQMC: Register Layout and Setup Phase

Defines the fixed `28`-register layout, parameter invariant `ParamsHold`, storage frontier
`denseQMCStorageBound`, and Phase 0 (`setupCode`) of the uniform Word-RAM DenseQMC program
(Theorem 2, `main.tex:830-832`):

* **Phase 0 (`setupCode`)**: reads `w = width%`, `n = mem[1]`, and `inputLen = mem[0]`, computes
  `h = min n (Nat.log 3 w)`, `m = n - h`, `3^h`, `2^h`, `3^m`, `2^m`, `2^(3^h) - 1`, `outBase`,
  `dataBase`, and writes the output header `mem[outBase] := 3^m` in `O(n + 1)` instructions.

## Main definitions

* `ParamsHold`: persistent register invariant across all five phases of DenseQMC.
* `denseQMCStorageBound`: explicit address frontier `3 + (2^n + w - 1) / w + 3^(n - h)`.
* `setupCode`: Phase 0 setup code.

## Main results

* `fits_vars_of_storageBound`, `inputFits_encodeTruthTable`: automatic word-fit of `n` and the
  packed truth table from `3 ≤ w` and `Fits w (denseQMCStorageBound w n)`.
* `setupCode_execBounded`: frontier-bounded correctness and `O(n)` step bound for Phase 0.
-/

public section

namespace Papers.arxiv_2302_10083

open Cslib.WordRAM

/-! ### Fixed 28-register layout -/

/-- Persistent constant `0`. -/
abbrev rZero : Fin 28 := 0
/-- Persistent constant `1`. -/
abbrev rOne : Fin 28 := 1
/-- Persistent constant `2`. -/
abbrev rTwo : Fin 28 := 2
/-- Persistent constant `3`. -/
abbrev rThree : Fin 28 := 3
/-- Machine word width `w`. -/
abbrev rW : Fin 28 := 4
/-- Number of Boolean variables `n`. -/
abbrev rN : Fin 28 := 5
/-- Bottom-layer dimension `h = min n (Nat.log 3 w)`. -/
abbrev rH : Fin 28 := 6
/-- Top-layer dimension `m = n - h`. -/
abbrev rM : Fin 28 := 7
/-- Bottom-layer block bit-size `3^h`. -/
abbrev rPow3h : Fin 28 := 8
/-- Bottom-layer binary slice bit-size `2^h`. -/
abbrev rPow2h : Fin 28 := 9
/-- Number of top-layer blocks `3^m`. -/
abbrev rNumBlk : Fin 28 := 10
/-- Number of binary top-layer blocks `2^m`. -/
abbrev rNumBin : Fin 28 := 11
/-- All-ones mask `2^(3^h) - 1`. -/
abbrev rAllOnes : Fin 28 := 12
/-- Output array header address `outBase = 2 + M`. -/
abbrev rOutBase : Fin 28 := 13
/-- Output array data base address `dataBase = 3 + M`. -/
abbrev rDataBase : Fin 28 := 14
/-- Scratch register 0. -/
abbrev rS0 : Fin 28 := 15
/-- Scratch register 1. -/
abbrev rS1 : Fin 28 := 16
/-- Scratch register 2. -/
abbrev rS2 : Fin 28 := 17
/-- Scratch register 3. -/
abbrev rS3 : Fin 28 := 18
/-- Scratch register 4. -/
abbrev rS4 : Fin 28 := 19
/-- Scratch register 5. -/
abbrev rS5 : Fin 28 := 20
/-- Scratch register 6. -/
abbrev rS6 : Fin 28 := 21
/-- Scratch register 7. -/
abbrev rS7 : Fin 28 := 22
/-- Scratch register 8. -/
abbrev rS8 : Fin 28 := 23
/-- Scratch register 9. -/
abbrev rS9 : Fin 28 := 24
/-- Scratch register 10. -/
abbrev rS10 : Fin 28 := 25
/-- Scratch register 11. -/
abbrev rS11 : Fin 28 := 26
/-- Scratch register 12. -/
abbrev rS12 : Fin 28 := 27

/-! ### Storage frontier, arithmetic fits, and persistent register invariant -/

/-- Exact memory address frontier accessed by DenseQMC:
input header (`1`) + `n` (`1`) + packed truth table (`M = (2^n + w - 1) / w`) +
output header (`1`) + `3^(n - h)` working/output blocks. -/
@[expose]
def denseQMCStorageBound (w n : ℕ) : ℕ :=
  3 + (2 ^ n + w - 1) / w + 3 ^ (n - min n (Nat.log 3 w))

/-- Additive decomposition of `denseQMCStorageBound w n`. -/
theorem denseQMCStorageBound_eq (w n : ℕ) :
    denseQMCStorageBound w n = 3 + (2 ^ n + w - 1) / w + 3 ^ (n - min n (Nat.log 3 w)) := rfl

/-- The top-layer block count `3^(n - h)` is bounded by `denseQMCStorageBound w n`. -/
theorem pow_three_le_storageBound (w n : ℕ) :
    3 ^ (n - min n (Nat.log 3 w)) ≤ denseQMCStorageBound w n :=
  Nat.le_add_left _ _

/-- Persistent register invariant holding after `setupCode` and preserved by every phase. -/
structure ParamsHold (w n : ℕ) (x : Data 28) : Prop where
  /-- `rZero = 0`. -/
  zero : x.regs rZero = 0
  /-- `rOne = 1`. -/
  one : x.regs rOne = 1
  /-- `rTwo = 2`. -/
  two : x.regs rTwo = 2
  /-- `rThree = 3`. -/
  three : x.regs rThree = 3
  /-- `rW = w`. -/
  width : x.regs rW = w
  /-- `rN = n`. -/
  vars : x.regs rN = n
  /-- `rH = min n (Nat.log 3 w)`. -/
  hReg : x.regs rH = min n (Nat.log 3 w)
  /-- `rM = n - min n (Nat.log 3 w)`. -/
  mReg : x.regs rM = n - min n (Nat.log 3 w)
  /-- `rPow3h = 3 ^ h`. -/
  pow3h : x.regs rPow3h = 3 ^ min n (Nat.log 3 w)
  /-- `rPow2h = 2 ^ h`. -/
  pow2h : x.regs rPow2h = 2 ^ min n (Nat.log 3 w)
  /-- `rNumBlk = 3 ^ m`. -/
  numBlk : x.regs rNumBlk = 3 ^ (n - min n (Nat.log 3 w))
  /-- `rNumBin = 2 ^ m`. -/
  numBin : x.regs rNumBin = 2 ^ (n - min n (Nat.log 3 w))
  /-- `rAllOnes = 2 ^ (3 ^ h) - 1`. -/
  allOnes : x.regs rAllOnes = 2 ^ (3 ^ min n (Nat.log 3 w)) - 1
  /-- `rOutBase = 2 + M`. -/
  outBase : x.regs rOutBase = 2 + (2 ^ n + w - 1) / w
  /-- `rDataBase = 3 + M`. -/
  dataBase : x.regs rDataBase = 3 + (2 ^ n + w - 1) / w

/-- Every `h = min n (Nat.log 3 w)` satisfies `3^h ≤ w` whenever `1 ≤ w`. -/
theorem pow_three_min_log_le {w n : ℕ} (hw : 1 ≤ w) :
    3 ^ min n (Nat.log 3 w) ≤ w :=
  (Nat.pow_le_pow_right (by decide) (min_le_right _ _)).trans
    (Nat.pow_log_le_self 3 (by omega))

/-- For `w ≥ 3`, `2 ^ min n (Nat.log 3 w) < w` strictly. -/
theorem pow_two_min_log_lt {w n : ℕ} (hw : 3 ≤ w) :
    2 ^ min n (Nat.log 3 w) < w := by
  have h3 : 3 ^ min n (Nat.log 3 w) ≤ w := pow_three_min_log_le (by omega)
  cases hh : min n (Nat.log 3 w) with
  | zero => omega
  | succ k =>
    rw [hh] at h3
    have hlt : 2 ^ (k + 1) < 3 ^ (k + 1) := Nat.pow_lt_pow_left (by decide) (by omega)
    omega

/-- For `w ≥ 3` and `Fits w (denseQMCStorageBound w n)`, `n` itself automatically fits in a
`w`-bit word (`Fits w n`). -/
theorem fits_vars_of_storageBound {w n : ℕ} (hw : 3 ≤ w)
    (hfit : Fits w (denseQMCStorageBound w n)) : Fits w n := by
  rw [fits_iff] at hfit ⊢
  unfold denseQMCStorageBound at hfit
  set h := min n (Nat.log 3 w)
  set m := n - h
  have h3h : 3 ^ h ≤ w := pow_three_min_log_le (by omega)
  have hh_lt_w : h < w := by
    have h2 : h < 3 ^ h := Nat.lt_pow_self (by decide : 1 < 3)
    omega
  have hw_le_half : w ≤ 2 ^ (w - 1) := by
    cases w with
    | zero => omega
    | succ k =>
      have hk : 2 ≤ k := by omega
      simp only [Nat.add_sub_cancel]
      clear hw hfit h3h hh_lt_w h m
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk2 : k = 1
        · subst hk2; decide
        · have hge : 2 ≤ k := by omega
          have := ih hge
          rw [pow_succ']
          omega
  by_cases hm : m ≤ 1
  · have hlt_w : w < 2 ^ w := Nat.lt_two_pow_self
    omega
  · have h2m_all : ∀ k, 2 ≤ k → 2 * k < 3 ^ k := by
      intro k
      induction k with
      | zero => omega
      | succ k ih =>
        intro hk
        by_cases hk2 : k = 1
        · subst hk2; decide
        · have := ih (by omega)
          rw [pow_succ']
          omega
    have h2m : 2 * m < 3 ^ m := h2m_all m (by omega)
    have h3m_lt : 3 ^ m < 2 ^ w := by
      have h3eq : 3 ^ m = 3 ^ (n - min n (Nat.log 3 w)) := rfl
      have hdiv0 : 0 ≤ (2 ^ n + w - 1) / w := Nat.zero_le _
      omega
    have hm_lt_half : m < 2 ^ (w - 1) := by
      have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
        cases w with
        | zero => omega
        | succ k => simp [pow_succ']
      omega
    have hpow : 2 ^ w = 2 ^ (w - 1) + 2 ^ (w - 1) := by
      cases w with
      | zero => omega
      | succ k => simp [pow_succ', two_mul]
    omega

/-- `InputFits w (encodeTruthTable w n f)` follows automatically from `3 ≤ w` and
`Fits w (denseQMCStorageBound w n)`. -/
theorem inputFits_encodeTruthTable {w n : ℕ} (f : Cslib.BooleanFunction n) (hw : 3 ≤ w)
    (hfit : Fits w (denseQMCStorageBound w n)) :
    InputFits w (encodeTruthTable w n f) := by
  refine ⟨?_, ?_⟩
  · rw [encodeTruthTable_length]
    exact hfit.of_le (by
      unfold denseQMCStorageBound
      have : 0 ≤ 3 ^ (n - min n (Nat.log 3 w)) := Nat.zero_le _
      omega)
  · intro x hx
    rcases encodeTruthTable_mem_eq_or_lt f hx with rfl | hlt
    · exact fits_vars_of_storageBound hw hfit
    · exact hlt

/-- Helper: memory-preserving register-only step preserves `ParamsHold` whenever all writes are
restricted to scratch registers `≥ 15`. -/
theorem ParamsHold.of_regs_eq {w n : ℕ} {x y : Data 28} (hx : ParamsHold w n x)
    (hpres : ∀ i : Fin 28, i.val < 15 → y.regs i = x.regs i) : ParamsHold w n y :=
  ⟨(hpres rZero (by decide)).trans hx.zero,
   (hpres rOne (by decide)).trans hx.one,
   (hpres rTwo (by decide)).trans hx.two,
   (hpres rThree (by decide)).trans hx.three,
   (hpres rW (by decide)).trans hx.width,
   (hpres rN (by decide)).trans hx.vars,
   (hpres rH (by decide)).trans hx.hReg,
   (hpres rM (by decide)).trans hx.mReg,
   (hpres rPow3h (by decide)).trans hx.pow3h,
   (hpres rPow2h (by decide)).trans hx.pow2h,
   (hpres rNumBlk (by decide)).trans hx.numBlk,
   (hpres rNumBin (by decide)).trans hx.numBin,
   (hpres rAllOnes (by decide)).trans hx.allOnes,
   (hpres rOutBase (by decide)).trans hx.outBase,
   (hpres rDataBase (by decide)).trans hx.dataBase⟩

/-! ### Phase 0: `setupCode` -/

/-- Register-only loop computing `h = min n (Nat.log 3 w)`, `3^h`, and `2^h`. -/
def setupHLoop : Code .standard 28 :=
  ram[
    rS0 ← rW / rThree;
    rS0 ← rS0 + rOne;
    rH ← #0;
    rPow3h ← #1;
    rPow2h ← #1;
    while rPow3h < rS0 do [
      if rH < rN then [
        rPow3h ← rPow3h * rThree;
        rPow2h ← rPow2h * rTwo;
        rH ← rH + rOne
      ] else [
        rS0 ← #0
      ]
    ]
  ]

/-- Register-only loop computing `m = n - h`, `3^m`, `2^m`, and `allOnes = 2^(3^h) - 1`. -/
def setupPowersCode : Code .standard 28 :=
  ram[
    rM ← rN - rH;
    rNumBlk ← #1;
    rNumBin ← #1;
    rS1 ← #0;
    while rS1 < rM do [
      rNumBlk ← rNumBlk * rThree;
      rNumBin ← rNumBin * rTwo;
      rS1 ← rS1 + rOne
    ];
    rS1 ← rPow3h - rOne;
    rS2 ← rOne <<< rS1;
    rS1 ← rS2 - rOne;
    rAllOnes ← rS1 + rS2
  ]

/-- Register-only constant initialization at the start of Phase 0. -/
def setupInitRegsCode : Code .standard 28 :=
  ram[
    rZero ← #0;
    rOne ← #1;
    rTwo ← #2;
    rThree ← #3;
    rW ← width%
  ]

/-- Register-only computation of `outBase` and `dataBase` from `inputLen`. -/
def setupBaseCode : Code .standard 28 :=
  ram[
    rOutBase ← rS0 + rOne;
    rDataBase ← rOutBase + rOne
  ]

/-- **Phase 0 (`setupCode`)**: initializes all persistent parameters and writes
`mem[outBase] := 3^m`. -/
def setupCode : Code .standard 28 :=
  ram[
    ⟪setupInitRegsCode⟫;
    rS0 ← *rZero;
    rN ← *rOne;
    ⟪setupBaseCode⟫;
    ⟪setupHLoop⟫;
    ⟪setupPowersCode⟫;
    *rOutBase ← rNumBlk
  ]

private theorem setupHLoop_execWithin {w n : ℕ} (hw : 3 ≤ w) (x : Data 28)
    (h1 : x.regs rOne = 1) (h2 : x.regs rTwo = 2) (h3 : x.regs rThree = 3)
    (hW : x.regs rW = w) (hN : x.regs rN = n) :
    ∃ y, ExecWithin w setupHLoop x y (6 * min n (Nat.log 3 w) + 13) ∧
      y.mem = x.mem ∧
      y.regs rH = min n (Nat.log 3 w) ∧
      y.regs rPow3h = 3 ^ min n (Nat.log 3 w) ∧
      y.regs rPow2h = 2 ^ min n (Nat.log 3 w) ∧
      (∀ i : Fin 28, i ≠ rS0 → i ≠ rH → i ≠ rPow3h → i ≠ rPow2h → y.regs i = x.regs i) := by
  have hfit0 : Fits w 0 := fits_zero w
  have hfit1 : Fits w 1 := fits_one (by omega)
  have hfitW : Fits w w := fits_self w
  have hfitDiv : Fits w (w / 3) := hfitW.of_le (Nat.div_le_self w 3)
  have hfitLim : Fits w (w / 3 + 1) := hfitW.of_le (by omega)
  unfold setupHLoop
  wram_exec [h1, h2, h3, hW, hN]
  set h := min n (Nat.log 3 w)
  let I (y : Data 28) : Prop :=
    y.mem = x.mem ∧
    (∀ i : Fin 28, i ≠ rS0 → i ≠ rH → i ≠ rPow3h → i ≠ rPow2h → y.regs i = x.regs i) ∧
    y.regs rH ≤ h ∧
    y.regs rPow3h = 3 ^ y.regs rH ∧
    y.regs rPow2h = 2 ^ y.regs rH ∧
    (y.regs rS0 = w / 3 + 1 ∨ (y.regs rS0 = 0 ∧ y.regs rH = h))
  let meas (y : Data 28) : ℕ :=
    (h - y.regs rH) + if y.regs rS0 = 0 then 0 else 1
  have hbody (y : Data 28) (hy : I y) (hc : (Cond.lt rPow3h rS0).Holds y) :
      ∃ z, ExecWithin w
        ram[if rH < rN then [rPow3h ← rPow3h * rThree; rPow2h ← rPow2h * rTwo; rH ← rH + rOne]
            else [rS0 ← #0]] y z 4 ∧ I z ∧ meas z < meas y := by
    obtain ⟨hym, hyf, hyh, hyp3, hyp2, hys0⟩ := hy
    have hy1 : y.regs rOne = 1 :=
      (hyf rOne (by decide) (by decide) (by decide) (by decide)).trans h1
    have hy2 : y.regs rTwo = 2 :=
      (hyf rTwo (by decide) (by decide) (by decide) (by decide)).trans h2
    have hy3 : y.regs rThree = 3 :=
      (hyf rThree (by decide) (by decide) (by decide) (by decide)).trans h3
    have hyN : y.regs rN = n := (hyf rN (by decide) (by decide) (by decide) (by decide)).trans hN
    have hs0_ne : y.regs rS0 ≠ 0 := by
      intro h0
      simp only [Cond.holds_lt, h0] at hc
      omega
    have hs0_eq : y.regs rS0 = w / 3 + 1 := by
      rcases hys0 with hEq | ⟨h0, _⟩
      · exact hEq
      · exact absurd h0 hs0_ne
    have h3_le_w : 3 ^ (y.regs rH + 1) ≤ w := by
      simp only [Cond.holds_lt, hyp3, hs0_eq] at hc
      rw [pow_succ]
      omega
    by_cases hltN : y.regs rH < n
    · have hh_lt_log : y.regs rH + 1 ≤ Nat.log 3 w :=
        Nat.le_log_of_pow_le (by decide) h3_le_w
      have hfit3 : Fits w (3 ^ y.regs rH * 3) := hfitW.of_le (by rw [← pow_succ]; exact h3_le_w)
      have hfit2 : Fits w (2 ^ y.regs rH * 2) :=
        hfitW.of_le ((Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)
          (by decide : 2 ≤ 3)).trans (by rw [← pow_succ]; exact h3_le_w))
      have hfitH : Fits w (y.regs rH + 1) := by
        have hlt3 : y.regs rH + 1 < 3 ^ (y.regs rH + 1) := Nat.lt_pow_self (by decide : 1 < 3)
        exact hfitW.of_le (by omega)
      wram_exec [hy1, hy2, hy3, hyN, hyp3, hyp2, hs0_eq]
      refine ⟨⟨hym, fun i hi0 hih hi3 hi2 ↦ by
        wram_simp [hi0, hih, hi3, hi2, hyf i hi0 hih hi3 hi2], ?_, ?_, ?_, ?_⟩, ?_⟩
      · wram_simp; omega
      · wram_simp [pow_succ]
      · wram_simp [pow_succ]
      · left; wram_simp [hs0_eq]
      · dsimp only [meas]; wram_simp [hs0_eq]; omega
    · have heq_h : y.regs rH = h := by omega
      wram_exec [hy1, hy2, hy3, hyN, hyp3, hyp2, hs0_eq]
      refine ⟨⟨hym, fun i hi0 hih hi3 hi2 ↦ by
        wram_simp [hi0, hih, hi3, hi2, hyf i hi0 hih hi3 hi2], ?_, ?_, ?_, ?_⟩, ?_⟩
      · wram_simp; omega
      · wram_simp [hyp3]
      · wram_simp [hyp2]
      · right; wram_simp [heq_h]
      · dsimp only [meas]; wram_simp [hs0_eq]; omega
  refine WP.of_spec (ExecWithin.loop_invariant (T := 4) I meas hbody ?_) ?_
  · refine ⟨rfl, fun i hi0 hih hi3 hi2 ↦ by wram_simp [hi0, hih, hi3, hi2],
      Nat.zero_le _, by wram_simp; rfl, by wram_simp; rfl, Or.inl (by wram_simp)⟩
  · rintro y ⟨⟨hym, hyf, hyh, hyp3, hyp2, hys0⟩, hstop⟩
    have hyh_eq : y.regs rH = h := by
      rcases hys0 with hs0 | ⟨_, heq⟩
      · simp only [Cond.holds_lt, hyp3, hs0, not_lt] at hstop
        have hgt : w < 3 ^ (y.regs rH + 1) := by rw [pow_succ]; omega
        have hge : Nat.log 3 w ≤ y.regs rH := by
          by_contra hlt
          have := Nat.pow_log_le_self 3 (by omega : w ≠ 0)
          have hle := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : y.regs rH + 1 ≤
            Nat.log 3 w)
          omega
        omega
      · exact heq
    refine ⟨?_, hym, hyh_eq, by rw [hyp3, hyh_eq], by rw [hyp2, hyh_eq], hyf⟩
    have hne0 : ¬(w / 3 + 1 = 0) := by omega
    wram_simp [meas, hne0]
    omega

private theorem setupPowersCode_execWithin {w n : ℕ} (hw : 3 ≤ w)
    (hfit : Fits w (denseQMCStorageBound w n)) (x : Data 28)
    (h1 : x.regs rOne = 1) (h2 : x.regs rTwo = 2) (h3 : x.regs rThree = 3)
    (hN : x.regs rN = n) (hH : x.regs rH = min n (Nat.log 3 w))
    (hP3 : x.regs rPow3h = 3 ^ min n (Nat.log 3 w)) :
    ∃ y, ExecWithin w setupPowersCode x y (5 * (n - min n (Nat.log 3 w)) + 10) ∧
      y.mem = x.mem ∧
      y.regs rM = n - min n (Nat.log 3 w) ∧
      y.regs rNumBlk = 3 ^ (n - min n (Nat.log 3 w)) ∧
      y.regs rNumBin = 2 ^ (n - min n (Nat.log 3 w)) ∧
      y.regs rAllOnes = 2 ^ (3 ^ min n (Nat.log 3 w)) - 1 ∧
      (∀ i : Fin 28, i ≠ rM → i ≠ rNumBlk → i ≠ rNumBin → i ≠ rAllOnes → i ≠ rS1 → i ≠ rS2 →
        y.regs i = x.regs i) := by
  set h := min n (Nat.log 3 w)
  set m := n - h
  have hfit0 : Fits w 0 := fits_zero w
  have hfit1 : Fits w 1 := fits_one (by omega)
  have hfit3m : Fits w (3 ^ m) := hfit.of_le (by
    unfold denseQMCStorageBound
    have h3eq : 3 ^ m = 3 ^ (n - min n (Nat.log 3 w)) := rfl
    have hdiv0 : 0 ≤ (2 ^ n + w - 1) / w := Nat.zero_le _
    omega)
  have hfitM : Fits w m := hfit3m.of_le (le_of_lt (Nat.lt_pow_self (by decide : 1 < 3)))
  have h3h_pos : 1 ≤ 3 ^ h := Nat.one_le_pow _ _ (by decide)
  have h3h_le : 3 ^ h ≤ w := pow_three_min_log_le (by omega)
  have hfit_half : Fits w (1 <<< (3 ^ h - 1)) := by
    rw [fits_iff, Nat.shiftLeft_eq, one_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hfit_all : Fits w ((1 <<< (3 ^ h - 1) - 1) + (1 <<< (3 ^ h - 1))) := by
    rw [fits_iff, Nat.shiftLeft_eq, one_mul]
    have hpos : 1 ≤ 2 ^ (3 ^ h - 1) := Nat.one_le_two_pow
    have heq : 2 ^ (3 ^ h - 1) - 1 + 2 ^ (3 ^ h - 1) = 2 ^ (3 ^ h) - 1 := by
      have hp : 2 ^ (3 ^ h) = 2 ^ (3 ^ h - 1) + 2 ^ (3 ^ h - 1) := by
        cases h3 : 3 ^ h with
        | zero => omega
        | succ k => simp [pow_succ', two_mul]
      omega
    rw [heq]
    have hle : 2 ^ (3 ^ h) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) h3h_le
    have hpos2 : 1 ≤ 2 ^ (3 ^ h) := Nat.one_le_two_pow
    omega
  unfold setupPowersCode
  wram_exec [h1, h2, h3, hN, hH, hP3]
  let P (k : ℕ) (y : Data 28) : Prop :=
    y.mem = x.mem ∧
    y.regs rM = m ∧
    y.regs rNumBlk = 3 ^ k ∧
    y.regs rNumBin = 2 ^ k ∧
    y.regs rOne = 1 ∧ y.regs rTwo = 2 ∧ y.regs rThree = 3 ∧
    y.regs rPow3h = 3 ^ h ∧
    (∀ i : Fin 28, i ≠ rM → i ≠ rNumBlk → i ≠ rNumBin → i ≠ rS1 → y.regs i = x.regs i)
  refine WP.of_spec (ExecWithin.loop_count (index := rS1) (limit := rM) (N := m) (T := 3) P
    (fun y hy ↦ hy.2.1) ?_ (by wram_simp; exact Nat.zero_le _) ?_) ?_
  · intro y hy hlt
    obtain ⟨hym, hyM, hyB, hyBin, hy1, hy2, hy3, hyp3, hyf⟩ := hy
    have hfit3 : Fits w (3 ^ y.regs rS1 * 3) :=
      hfit3m.of_le (by rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega))
    have hfit2 : Fits w (2 ^ y.regs rS1 * 2) :=
      hfit3m.of_le ((Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)
        (by decide : 2 ≤ 3)).trans
        (by rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)))
    have hfitK : Fits w (y.regs rS1 + 1) := hfitM.of_le (by omega)
    wram_exec [hy1, hy2, hy3, hyB, hyBin]
    refine ⟨⟨hym, by wram_simp [hyM], by wram_simp [pow_succ],
      by wram_simp [pow_succ], by wram_simp [hy1], by wram_simp [hy2], by wram_simp [hy3],
      by wram_simp [hyp3], fun i him hib hibin his1 ↦ by
        wram_simp [him, hib, hibin, his1, hyf i him hib hibin his1]⟩, by wram_simp⟩
  · refine ⟨rfl, by wram_simp; rfl, by wram_simp; rfl, by wram_simp; rfl, by wram_simp [h1],
      by wram_simp [h2], by wram_simp [h3], by wram_simp [hP3],
      fun i him hib hibin his1 ↦ by wram_simp [him, hib, hibin, his1]⟩
  · rintro y ⟨⟨hym, hyM, hyB, hyBin, hy1, hy2, hy3, hyp3, hyf⟩, _⟩
    have hfit_sub : Fits w (3 ^ h - 1) := (fits_self w).of_le (by omega)
    have hfit_sub2 : Fits w (1 <<< (3 ^ h - 1) - 1) := hfit_half.of_le (Nat.sub_le _ _)
    wram_exec [hy1, hyp3]
    have hall_eq : (1 <<< (3 ^ h - 1) - 1) + (1 <<< (3 ^ h - 1)) = 2 ^ (3 ^ h) - 1 := by
      rw [Nat.shiftLeft_eq, one_mul]
      have hp : 2 ^ (3 ^ h) = 2 ^ (3 ^ h - 1) + 2 ^ (3 ^ h - 1) := by
        cases h3k : 3 ^ h with
        | zero => omega
        | succ k => simp [pow_succ', two_mul]
      have hpos : 1 ≤ 2 ^ (3 ^ h - 1) := Nat.one_le_two_pow
      omega
    refine ⟨hym, by wram_simp [hyM], by wram_simp [hyB],
      by wram_simp [hyBin], by wram_simp; exact hall_eq,
      fun i him hib hibin hia his1 his2 ↦ by
        wram_simp [him, hib, hibin, hia, his1, his2, hyf i him hib hibin his1]⟩

/-- **Phase 0 (`setupCode`) specification**: starting from `Data.init (encodeTruthTable w n f)`,
executes within `11 * n + 32` instructions with all memory accesses strictly below
`denseQMCStorageBound w n`, establishes `ParamsHold w n`, preserves all input words at
`2 .. 2 + M - 1`, writes `mem[outBase] = 3^m`, and keeps `mem[dataBase + k] = 0` for all `k`. -/
theorem setupCode_execBounded {w n : ℕ} (f : Cslib.BooleanFunction n) (hw : 3 ≤ w)
    (hfit : Fits w (denseQMCStorageBound w n)) :
    let L := denseQMCStorageBound w n
    let M := (2 ^ n + w - 1) / w
    let outBase := 2 + M
    let m := n - min n (Nat.log 3 w)
    ∃ y, ExecBounded w L setupCode (.init (encodeTruthTable w n f)) y (11 * n + 33) ∧
      ParamsHold w n y ∧
      y.mem = Function.update (Data.init (encodeTruthTable w n f) : Data 28).mem outBase (3 ^ m)
        := by
  intro L M outBase m
  set inp := encodeTruthTable w n f
  have hlen : inp.length = 1 + M := encodeTruthTable_length w n f
  have hL_ge : 3 ≤ L := by
    dsimp only [L, denseQMCStorageBound]
    have : 0 ≤ (2 ^ n + w - 1) / w := Nat.zero_le _
    have : 0 ≤ 3 ^ (n - min n (Nat.log 3 w)) := Nat.zero_le _
    omega
  have h0_lt : 0 < L := by omega
  have h1_lt : 1 < L := by omega
  have hout_lt : outBase < L := by
    have h3m_pos : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by decide)
    dsimp only [L, denseQMCStorageBound, outBase, M, m] at h3m_pos ⊢
    omega
  have hmem0 : (Data.init inp : Data 28).mem 0 = 1 + M := by
    simp [Data.init, hlen]
  have hmem1 : (Data.init inp : Data 28).mem 1 = n := by
    rw [Data.init_mem_succ]
    exact encodeTruthTable_getD_zero w n f
  have hfit0 : Fits w 0 := fits_zero w
  have hfit1 : Fits w 1 := fits_one (by omega)
  have hfit2 : Fits w 2 := by
    rw [fits_iff]; have : 8 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw; omega
  have hfit3 : Fits w 3 := by
    rw [fits_iff]; have : 8 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw; omega
  have hfitOut : Fits w outBase := hfit.of_le (by omega)
  have hfitData : Fits w (outBase + 1) := hfit.of_le (by
    have h3m_pos : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by decide)
    dsimp only [L, denseQMCStorageBound, outBase, M, m] at h3m_pos ⊢
    omega)
  -- Step 1: 5 reg-only init ops
  set x1 : Data 28 :=
    (((((Data.init inp : Data 28).set rZero 0).set rOne 1).set rTwo 2).set rThree 3).set rW w
  have hstep1 : ExecBounded w L setupInitRegsCode (.init inp) x1 5 :=
    ExecBounded.const hfit0 |>.seq (ExecBounded.const hfit1 |>.seq
      (ExecBounded.const hfit2 |>.seq (ExecBounded.const hfit3 |>.seq ExecBounded.width)))
  -- Step 2: load mem[0] and mem[1]
  have hstep2 : ExecBounded (B := .standard) w L (Code.op (.load rS0 rZero))
      x1 (x1.set rS0 (1 + M)) 1 := by
    have haddr : x1.regs rZero = 0 := by wram_simp [x1]
    have hload := ExecBounded.load (B := .standard) (w := w) (L := L) (d := rS0) (a := rZero) (x :=
      x1)
      (by rw [haddr]; exact h0_lt)
    simpa only [haddr, x1, Data.set_mem, hmem0] using hload
  set x2 := x1.set rS0 (1 + M)
  have hstep3 : ExecBounded (B := .standard) w L (Code.op (.load rN rOne))
      x2 (x2.set rN n) 1 := by
    have haddr : x2.regs rOne = 1 := by wram_simp [x2, x1]
    have hload := ExecBounded.load (B := .standard) (w := w) (L := L) (d := rN) (a := rOne) (x :=
      x2)
      (by rw [haddr]; exact h1_lt)
    simpa only [haddr, x2, x1, Data.set_mem, hmem1] using hload
  set x3 := x2.set rN n
  -- Step 3: compute outBase and dataBase
  have hstep4_raw : ∃ z, ExecWithin w setupBaseCode x3 z 2 ∧
      z = (x3.set rOutBase outBase).set rDataBase (outBase + 1) := by
    have hx3_s0 : x3.regs rS0 = 1 + M := by simp only [x3, x2, x1]; wram_simp
    have hx3_1 : x3.regs rOne = 1 := by simp only [x3, x2, x1]; wram_simp
    have hfitOut' : Fits w (1 + M + 1) := hfitOut.of_le (by dsimp only [outBase]; omega)
    have hfitData' : Fits w (1 + M + 1 + 1) := hfitData.of_le (by dsimp only [outBase]; omega)
    unfold setupBaseCode
    wram_exec [hx3_s0, hx3_1]
    ext i
    · by_cases hdb : i = rDataBase
      · subst hdb; wram_simp; dsimp only [outBase]; omega
      · by_cases hob : i = rOutBase
        · subst hob; wram_simp; dsimp only [outBase]; omega
        · wram_simp [hdb, hob]
    · rfl
  obtain ⟨_, hstep4_ew, hstep4_eq⟩ := hstep4_raw
  have hstep4 : ExecBounded w L setupBaseCode
      x3 ((x3.set rOutBase outBase).set rDataBase (outBase + 1)) 2 :=
    hstep4_eq ▸ ExecBounded.of_execWithin_regOnly (by decide) hstep4_ew
  set x4 := (x3.set rOutBase outBase).set rDataBase (outBase + 1)
  -- Step 4: setupHLoop (reg-only)
  obtain ⟨x5, hx5_exec, hx5_mem, hx5_H, hx5_p3, hx5_p2, hx5_pres⟩ :=
    setupHLoop_execWithin (n := n) hw x4 (by simp only [x4, x3, x2, x1]; wram_simp)
      (by simp only [x4, x3, x2, x1]; wram_simp) (by simp only [x4, x3, x2, x1]; wram_simp)
      (by simp only [x4, x3, x2, x1]; wram_simp) (by simp only [x4, x3, x2, x1]; wram_simp)
  have hstep5 : ExecBounded w L setupHLoop x4 x5 (6 * min n (Nat.log 3 w) + 13) :=
    ExecBounded.of_execWithin_regOnly (by decide) hx5_exec
  -- Step 5: setupPowersCode (reg-only)
  obtain ⟨x6, hx6_exec, hx6_mem, hx6_M, hx6_blk, hx6_bin, hx6_all, hx6_pres⟩ :=
    setupPowersCode_execWithin hw hfit x5
      ((hx5_pres rOne (by decide) (by decide) (by decide) (by decide)).trans
        (by simp only [x4, x3, x2, x1]; wram_simp))
      ((hx5_pres rTwo (by decide) (by decide) (by decide) (by decide)).trans
        (by simp only [x4, x3, x2, x1]; wram_simp))
      ((hx5_pres rThree (by decide) (by decide) (by decide) (by decide)).trans
        (by simp only [x4, x3, x2, x1]; wram_simp))
      ((hx5_pres rN (by decide) (by decide) (by decide) (by decide)).trans
        (by simp only [x4, x3, x2, x1]; wram_simp))
      hx5_H hx5_p3
  have hstep6 : ExecBounded w L setupPowersCode x5 x6 (5 * m + 10) :=
    ExecBounded.of_execWithin_regOnly (by decide) hx6_exec
  -- Step 6: store mem[outBase] := 3^m
  have hx6_out : x6.regs rOutBase = outBase :=
    (hx6_pres rOutBase (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans
      ((hx5_pres rOutBase (by decide) (by decide) (by decide) (by decide)).trans
        (by wram_simp [x4]))
  have hstep7 : ExecBounded (B := .standard) w L (.op (.store rOutBase rNumBlk))
      x6 (x6.write outBase (3 ^ m)) 1 := by
    have hst := ExecBounded.store (B := .standard) (w := w) (L := L) (a := rOutBase) (s := rNumBlk)
      (x := x6) (by rw [hx6_out]; exact hout_lt)
    simpa only [hx6_out, hx6_blk] using hst
  -- Assemble all 7 steps directly matching `setupCode`
  have hfull : ExecBounded w L setupCode (.init inp) (x6.write outBase (3 ^ m)) (11 * n + 33) := by
    refine (hstep1.seq (hstep2.seq (hstep3.seq (hstep4.seq
      (hstep5.seq (hstep6.seq hstep7)))))).mono ?_
    omega
  refine ⟨x6.write outBase (3 ^ m), hfull, ?_, ?_⟩
  · have h65 (i : Fin 28) (h1 : i ≠ rM) (h2 : i ≠ rNumBlk) (h3 : i ≠ rNumBin) (h4 : i ≠ rAllOnes)
        (h5 : i ≠ rS1) (h6 : i ≠ rS2) (h7 : i ≠ rS0) (h8 : i ≠ rH) (h9 : i ≠ rPow3h)
        (h10 : i ≠ rPow2h) : x6.regs i = x4.regs i :=
      (hx6_pres i h1 h2 h3 h4 h5 h6).trans (hx5_pres i h7 h8 h9 h10)
    constructor <;> simp only [Data.write_regs]
    · exact (h65 rZero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans
        (by simp only [x4, x3, x2, x1]; wram_simp)
    · exact (h65 rOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans
        (by simp only [x4, x3, x2, x1]; wram_simp)
    · exact (h65 rTwo (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans
        (by simp only [x4, x3, x2, x1]; wram_simp)
    · exact (h65 rThree (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans
        (by simp only [x4, x3, x2, x1]; wram_simp)
    · exact (h65 rW (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans
        (by simp only [x4, x3, x2, x1]; wram_simp)
    · exact (h65 rN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans
        (by simp only [x4, x3, x2, x1]; wram_simp)
    · exact (hx6_pres rH (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans
        hx5_H
    · exact hx6_M
    · exact (hx6_pres rPow3h (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hx5_p3
    · exact (hx6_pres rPow2h (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hx5_p2
    · exact hx6_blk
    · exact hx6_bin
    · exact hx6_all
    · exact hx6_out
    · exact (h65 rDataBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans
        (by simp only [x4]; wram_simp; dsimp only [outBase, M]; omega)
  · simp only [Data.write_mem, hx6_mem, hx5_mem, x4, x3, x2, x1, Data.set_mem]

end Papers.arxiv_2302_10083
